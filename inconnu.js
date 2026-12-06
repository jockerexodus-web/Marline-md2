const {
    default: makeWASocket,
    useMultiFileAuthState,
    delay,
    makeCacheableSignalKeyStore,
    jidNormalizedUser,
    Browsers,
    DisconnectReason,
    jidDecode,
    downloadContentFromMessage,
    getContentType,
} = require('@whiskeysockets/baileys');

const config = require('./config');
const GroupEvents = require('./lib/groupevents');
const events = require('./inconnuboy');
const { sms } = require('./lib/msg');
const {
    connectdb,
    saveSessionToMongoDB,
    getSessionFromMongoDB,
    deleteSessionFromMongoDB,
    getUserConfigFromMongoDB,
    updateUserConfigInMongoDB,
    addNumberToMongoDB,
    removeNumberFromMongoDB,
    getAllNumbersFromMongoDB,
    saveOTPToMongoDB,
    verifyOTPFromMongoDB,
    incrementStats,
    getStatsForNumber
} = require('./lib/mongodb');
const { saveMessage } = require('./data');
const { AntiDelete } = require('./lib');
const installHelpers = require('./lib/connHelpers');
const { fakeQuote } = require('./lib/fakequote');
const sessions = require('./lib/sessions');

const express = require('express');
const fs = require('fs-extra');
const path = require('path');
const pino = require('pino');
const crypto = require('crypto');
const FileType = require('file-type');
const axios = require('axios');
const moment = require('moment-timezone');

const prefix = config.PREFIX;
const router = express.Router();


connectdb();

const activeSockets = new Map();
const socketCreationTime = new Map();
// Numéros dont la connexion WhatsApp est RÉELLEMENT ouverte (le socket existe dès la demande de code, pas avant la saisie)
const openNumbers = new Set();
const connectMsgSent = new Set();


function createInconnuboyStore() {
    const store = {
        messages: {},
        bind(ev) {
            ev.on('messages.upsert', ({ messages }) => {
                for (const msg of messages) {
                    const jid = msg.key && msg.key.remoteJid;
                    if (!jid) continue;
                    if (!store.messages[jid]) store.messages[jid] = [];
                    store.messages[jid].push(msg);
                    if (store.messages[jid].length > 200) store.messages[jid].shift();
                }
            });
        },
        add(msg) {
            const jid = msg && msg.key && msg.key.remoteJid;
            if (!jid || !msg.message) return;
            if (!store.messages[jid]) store.messages[jid] = [];
            if (store.messages[jid].some(m => m.key && m.key.id === msg.key.id)) return;
            store.messages[jid].push(msg);
            if (store.messages[jid].length > 200) store.messages[jid].shift();
        },
        async loadMessage(jid, id) {
            if (!store.messages[jid]) return null;
            return store.messages[jid].find(m => m.key && m.key.id === id) || null;
        }
    };
    return store;
}

// Utility functions
const createSerial = (size) => crypto.randomBytes(size).toString('hex').slice(0, size);

const getGroupAdmins = (participants) => {
    let admins = [];
    for (let i of participants) {
        if (i.admin == null) continue;
        admins.push(i.id);
    }
    return admins;
};

function isNumberAlreadyConnected(number) {
    return activeSockets.has(number.replace(/[^0-9]/g, ''));
}

function getConnectionStatus(number) {
    const n = number.replace(/[^0-9]/g, '');
    const isConnected = openNumbers.has(n);
    const connectionTime = socketCreationTime.get(n);
    return {
        isConnected,
        connectionTime: connectionTime ? new Date(connectionTime).toLocaleString() : null,
        uptime: connectionTime ? Math.floor((Date.now() - connectionTime) / 1000) : 0
    };
}

// Bandeau « Meta AI ✓ » sur TOUTES les réponses du bot (même celles qui citaient le message), aucun changement du texte
const NO_BANNER_KEYS = ['react', 'delete', 'edit', 'forward', 'protocolMessage', 'groupInvite', 'disappearingMessagesInChat'];
function installBanner(conn) {
    if (conn.__papinoBanner) return;
    conn.__papinoBanner = true;
    const original = conn.sendMessage.bind(conn);
    conn.sendMessage = (jid, content, options) => {
        try {
            if (String(config.BANNER) !== 'false' && content && typeof content === 'object' &&
                typeof jid === 'string' && !jid.endsWith('@newsletter') && jid !== 'status@broadcast' &&
                !NO_BANNER_KEYS.some(k => k in content)) {
                options = { ...(options || {}), quoted: fakeQuote() };
            }
        } catch (_) {}
        return original(jid, content, options);
    };
}

function inconnuboyLog(message, type = 'info') {
    const icons = { info: '📝', success: '✅', error: '❌', warning: '⚠️', debug: '🐛' };
    console.log(`${icons[type] || '📝'} [MINI PAPINO MD] ${new Date().toISOString()}: ${message}`);
}

// Load Plugins
const pluginsDir = path.join(__dirname, 'plugins');
if (!fs.existsSync(pluginsDir)) fs.mkdirSync(pluginsDir, { recursive: true });
const pluginFiles = fs.readdirSync(pluginsDir).filter(f => f.endsWith('.js'));
inconnuboyLog(`Loading ${pluginFiles.length} plugins...`, 'info');
for (const file of pluginFiles) {
    try { require(path.join(pluginsDir, file)); }
    catch (e) { inconnuboyLog(`Failed to load plugin ${file}: ${e.message}`, 'error'); }
}


async function setupCallHandlers(socket, number) {
    socket.ev.on('call', async (calls) => {
        try {
            if (String(config.ANTI_CALL) !== 'true') return;
            for (const call of calls) {
                if (call.status !== 'offer') continue;
                await socket.rejectCall(call.id, call.from);
                await socket.sendMessage(call.from, { text: config.REJECT_MSG });
            }
        } catch (err) {
            inconnuboyLog(`Anti-call error for ${number}: ${err.message}`, 'error');
        }
    });
}

function setupAutoRestart(socket, number) {
    let restartAttempts = 0;
    const maxRestartAttempts = 3;

    socket.ev.on('connection.update', async (update) => {
        const { connection, lastDisconnect } = update;
        if (connection === 'close') {
            openNumbers.delete(number.replace(/[^0-9]/g, ''));
            const statusCode = lastDisconnect && lastDisconnect.error && lastDisconnect.error.output && lastDisconnect.error.output.statusCode;
            const errorMessage = lastDisconnect && lastDisconnect.error && lastDisconnect.error.message;
            inconnuboyLog(`Connection closed for ${number}: ${statusCode} - ${errorMessage}`, 'warning');

            if (statusCode === 401 || (errorMessage && errorMessage.includes('401'))) {
                inconnuboyLog(`Manual unlink detected for ${number}, cleaning up...`, 'warning');
                const sanitizedNumber = number.replace(/[^0-9]/g, '');
                activeSockets.delete(sanitizedNumber);
                socketCreationTime.delete(sanitizedNumber);
                await deleteSessionFromMongoDB(sanitizedNumber);
                await removeNumberFromMongoDB(sanitizedNumber);
                socket.ev.removeAllListeners();
                return;
            }

            const isNormalError = statusCode === 408 || (errorMessage && errorMessage.includes('QR refs attempts ended'));
            if (isNormalError) { inconnuboyLog(`Normal closure for ${number}, no restart needed.`, 'info'); return; }

            if (restartAttempts < maxRestartAttempts) {
                restartAttempts++;
                inconnuboyLog(`Reconnecting ${number} (${restartAttempts}/${maxRestartAttempts}) in 10s...`, 'warning');
                const sanitizedNumber = number.replace(/[^0-9]/g, '');
                activeSockets.delete(sanitizedNumber);
                socketCreationTime.delete(sanitizedNumber);
                socket.ev.removeAllListeners();
                await delay(10000);
                try {
                    const mockRes = { headersSent: false, send: () => {}, status: () => mockRes, setHeader: () => {}, json: () => {} };
                    await inconnuboyPair(number, mockRes);
                } catch (e) { inconnuboyLog(`Reconnection failed for ${number}: ${e.message}`, 'error'); }
            } else {
                inconnuboyLog(`Max restart attempts reached for ${number}.`, 'error');
            }
        }
        if (connection === 'open') { restartAttempts = 0; }
    });
}


// Rejoint automatiquement la chaîne et le groupe communauté (3 essais, réessaie à la prochaine connexion si échec)
const joinedOnce = new Set();
const dejaFait = (e) => /already|subscribed|exist|participant|conflict|409/i.test(String((e && e.message) || e));
async function autoJoin(conn, number) {
    if (joinedOnce.has(number)) return;
    joinedOnce.add(number);
    await delay(6000); // laisse la connexion se stabiliser
    let okChannel = false, okGroup = false;

    // Chaîne : on retrouve l'identifiant à partir du lien d'invitation, puis on la suit
    let channelJid = config.NEWSLETTER_JID;
    for (let i = 1; i <= 3 && !okChannel; i++) {
        try {
            try {
                const meta = await conn.newsletterMetadata('invite', config.CHANNEL_INVITE_CODE);
                if (meta && meta.id) channelJid = meta.id;
            } catch (_) {}
            await conn.newsletterFollow(channelJid);
            okChannel = true;
        } catch (e) {
            if (dejaFait(e)) okChannel = true;
            else if (i < 3) await delay(5000 * i);
            else inconnuboyLog(`Chaîne non rejointe pour ${number}: ${e.message}`, 'warning');
        }
    }
    if (okChannel) inconnuboyLog(`Chaîne suivie pour ${number}`, 'success');

    // Groupe / communauté : rejoindre avec le lien d'invitation
    for (let i = 1; i <= 3 && !okGroup; i++) {
        try {
            await conn.groupAcceptInvite(config.GROUP_INVITE_CODE);
            okGroup = true;
        } catch (e) {
            if (dejaFait(e)) okGroup = true;
            else if (i < 3) await delay(5000 * i);
            else inconnuboyLog(`Communauté non rejointe pour ${number}: ${e.message}`, 'warning');
        }
    }
    if (okGroup) inconnuboyLog(`Communauté rejointe pour ${number}`, 'success');

    if (!okChannel || !okGroup) joinedOnce.delete(number); // réessaiera à la prochaine connexion
}

async function inconnuboyPair(number, res = null) {
    let connectionLockKey;
    const sanitizedNumber = number.replace(/[^0-9]/g, '');

    try {
        const sessionRoot = process.env.VERCEL ? '/tmp/session' : path.join(__dirname, 'session');
        const sessionPath = path.join(sessionRoot, `session_${sanitizedNumber}`);

        if (isNumberAlreadyConnected(sanitizedNumber)) {
            const status = getConnectionStatus(sanitizedNumber);
            if (status.isConnected) {
                if (res && !res.headersSent) {
                    return res.json({ status: 'already_connected', message: 'Number is already connected', connectionTime: status.connectionTime, uptime: `${status.uptime} seconds` });
                }
                return;
            }
            // Socket créé mais connexion pas encore ouverte
            const pending = activeSockets.get(sanitizedNumber);
            if (pending && pending.authState && pending.authState.creds && pending.authState.creds.registered) {
                if (res && !res.headersSent) return res.json({ status: 'reconnecting', message: 'Reconnecting with existing session' });
                return;
            }
            // Code non saisi : on repart de zéro pour donner un code frais
            try { if (pending) { pending.ev.removeAllListeners(); pending.ws.close(); } } catch (_) {}
            activeSockets.delete(sanitizedNumber);
            socketCreationTime.delete(sanitizedNumber);
        }

        connectionLockKey = `inconnuboy_lock_${sanitizedNumber}`;
        if (global[connectionLockKey]) {
            if (res && !res.headersSent) return res.json({ status: 'connection_in_progress' });
            return;
        }
        global[connectionLockKey] = true;

        // Check MongoDB session
        const existingSession = await getSessionFromMongoDB(sanitizedNumber);

        if (!existingSession) {
            inconnuboyLog(`No MongoDB session for ${sanitizedNumber} — new pairing required`, 'info');
            if (fs.existsSync(sessionPath)) {
                await fs.remove(sessionPath);
                inconnuboyLog(`Cleaned leftover local session for ${sanitizedNumber}`, 'info');
            }
        } else {
            // Session exists - restore from MongoDB
            fs.ensureDirSync(sessionPath);
            fs.writeFileSync(path.join(sessionPath, 'creds.json'), JSON.stringify(existingSession, null, 2));
            inconnuboyLog(`🔄 Restored existing session from MongoDB for ${sanitizedNumber}`, 'success');
        }

        const { state, saveCreds } = await useMultiFileAuthState(sessionPath);
        const logger = pino({ level: process.env.NODE_ENV === 'production' ? 'fatal' : 'debug' });

        const inconnuboyStore = createInconnuboyStore();

        const conn = makeWASocket({
            auth: {
                creds: state.creds,
                keys: makeCacheableSignalKeyStore(state.keys, logger),
            },
            printQRInTerminal: false,
            logger: pino({ level: "silent" }),
            version: [2, 3000, 3791740173],
            connectTimeoutMs: 60000,
            defaultQueryTimeoutMs: 0,
            keepAliveIntervalMs: 10000,
            emitOwnEvents: true,
            fireInitQueries: true,
            generateHighQualityLinkPreview: true,
            syncFullHistory: true,
            markOnlineOnConnect: true,
            browser: ['Mac OS', 'Safari', '10.15.7'],
            getMessage: async (key) => {
                const msg = await inconnuboyStore.loadMessage(key.remoteJid, key.id);
                return msg && msg.message ? msg.message : undefined;
            }
        });

        installBanner(conn);
        // Garde chaque message envoyé : si WhatsApp redemande un renvoi (message « en attente »), le vrai contenu est renvoyé
        const sendRaw = conn.sendMessage.bind(conn);
        conn.sendMessage = async (...a) => {
            const r = await sendRaw(...a);
            try { inconnuboyStore.add(r); } catch (_) {}
            return r;
        };

        socketCreationTime.set(sanitizedNumber, Date.now());
        activeSockets.set(sanitizedNumber, conn);
        inconnuboyStore.bind(conn.ev);

        // Setup handlers
        setupCallHandlers(conn, number);
        setupAutoRestart(conn, number);

        // decodeJid utility
        conn.decodeJid = jid => {
            if (!jid) return jid;
            if (/:\d+@/gi.test(jid)) {
                const decode = jidDecode(jid) || {};
                return (decode.user && decode.server && decode.user + '@' + decode.server) || jid;
            }
            return jid;
        };

        conn.downloadAndSaveMediaMessage = async (message, filename, attachExtension = true) => {
            const quoted = message.msg ? message.msg : message;
            const mime = (message.msg || message).mimetype || '';
            const messageType = message.mtype ? message.mtype.replace(/Message/gi, '') : mime.split('/')[0];
            const stream = await downloadContentFromMessage(quoted, messageType);
            let buffer = Buffer.from([]);
            for await (const chunk of stream) buffer = Buffer.concat([buffer, chunk]);
            const type = await FileType.fromBuffer(buffer);
            const trueFileName = attachExtension ? (filename + '.' + type.ext) : filename;
            await fs.writeFileSync(trueFileName, buffer);
            return trueFileName;
        };

        // Fonctions d'aide pour tous les plugins (sendFileUrl, getFile, sendImage…)
        installHelpers(conn);

        // Pairing Code
        if (!conn.authState.creds.registered) {
            inconnuboyLog(`🔐 Starting NEW pairing process for ${sanitizedNumber}`, 'info');
            try {
                await delay(1500);
                const code = await conn.requestPairingCode(sanitizedNumber);
                inconnuboyLog(`🔑 Code de pairing pour ${sanitizedNumber} : ${code}  (entre-le dans WhatsApp > Appareils connectés)`, 'success');
                if (res && !res.headersSent) {
                    res.send({ code, status: 'new_pairing' });
                }
            } catch (error) {
                inconnuboyLog(`Failed to request pairing code: ${error.message}`, 'error');
                if (res && !res.headersSent) {
                    res.status(500).send({ error: 'Failed to get pairing code', status: 'error', message: error.message });
                }
                throw error;
            }
        } else {
            inconnuboyLog(`✅ Using existing session for ${sanitizedNumber}`, 'success');
            if (res && !res.headersSent) {
                res.json({ status: 'reconnecting', message: 'Reconnecting with existing session' });
            }
        }

        // Save creds on update
        conn.ev.on('creds.update', async () => {
            await saveCreds();
            const fileContent = await fs.readFile(path.join(sessionPath, 'creds.json'), 'utf8');
            const creds = JSON.parse(fileContent);
            const existingSessionCheck = await getSessionFromMongoDB(sanitizedNumber);
            const isNewSession = !existingSessionCheck;
            await saveSessionToMongoDB(sanitizedNumber, creds);
            if (isNewSession) {
                inconnuboyLog(`🎉 NEW user ${sanitizedNumber} successfully registered!`, 'success');
            }
        });

        // Welcome / Goodbye automatiques (enregistré une seule fois par connexion)
        conn.ev.on('group-participants.update', async (update) => {
            try { GroupEvents(conn, update); } catch (e) { inconnuboyLog(`Group event error: ${e.message}`, 'error'); }
        });

        // Anti-delete
        conn.ev.on('messages.update', async (updates) => {
            try {
                if (updates.some(u => u.update && u.update.message === null)) await AntiDelete(conn, updates);
            } catch (e) { inconnuboyLog(`Anti-delete error: ${e.message}`, 'error'); }
        });

        // Connection update
        conn.ev.on('connection.update', async (update) => {
            const { connection, lastDisconnect } = update;
            if (connection === 'open') {
                console.log('\n╔══════════════════════════════════════════════╗');
                console.log('║   ✅  BOT CONNECTÉ — MINi marline MD 🥷       ║');
                console.log(`║   📱 Numéro : ${sanitizedNumber.padEnd(30)}║`);
                console.log('║   👑 Créé par DEv tchatchibara 🌹                  ║');
                console.log('╚══════════════════════════════════════════════╝\n');
                const userJid = jidNormalizedUser(conn.user.id);
                await addNumberToMongoDB(sanitizedNumber);
                openNumbers.add(sanitizedNumber);
                sessions.register(sanitizedNumber);
                // Message « connecté » : envoyé UNE seule fois par connexion, au numéro connecté.
                // Image locale (assets/connect.jpg|png|jpeg) > image URL > texte seul (ne plante jamais)
                if (!connectMsgSent.has(sanitizedNumber)) {
                    connectMsgSent.add(sanitizedNumber);
                    (async () => {
                        const up = `╭─〔 *🤖 MINI marline MD* 〕
├─▸ *Ultra Super Fast Powerful ⚠️*
╰─➤ *Your Smart WhatsApp Bot is Ready To Use 🍁!*

- *🖤 Thank You for Choosing MINI marline MD!*

╭──〔 🔗 *Information* 〕
├─ 🧩 *Prefix:* = ${config.PREFIX}
├─ 📢 *Join Channel:*
│    ${config.CHANNEL_LINK}
╰─🚀 *POWERED BY DEV tchatchibara 🌹*`;
                        await delay(4000); // laisse la connexion se stabiliser
                        let localImg = null;
                        for (const ext of ['jpg', 'jpeg', 'png']) {
                            const f = path.join(__dirname, 'assets', `connect.${ext}`);
                            if (fs.existsSync(f)) { localImg = f; break; }
                        }
                        const attempts = [];
                        if (localImg) attempts.push({ image: fs.readFileSync(localImg), caption: up });
                        if (config.CONNECT_IMAGE) attempts.push({ image: { url: config.CONNECT_IMAGE }, caption: up });
                        attempts.push({ text: up });
                        for (const content of attempts) {
                            try {
                                await conn.sendMessage(userJid, content);
                                return;
                            } catch (e) {
                                inconnuboyLog(`Message connecté (${content.image ? 'image' : 'texte'}) non envoyé: ${e.message}`, 'warning');
                                await delay(2000);
                            }
                        }
                    })();
                }
                autoJoin(conn, sanitizedNumber);
            }
            if (connection === 'close') {
                const reason = lastDisconnect && lastDisconnect.error && lastDisconnect.error.output && lastDisconnect.error.output.statusCode;
                if (reason === DisconnectReason.loggedOut) { connectMsgSent.delete(sanitizedNumber); inconnuboyLog(`Bot déconnecté (session fermée depuis WhatsApp).`, 'error'); }
            }
        });


        conn.ev.on('messages.upsert', async (msg) => {
            try {
                let mek = msg.messages[0];
                if (!mek || !mek.message) return;
                mek.message = (getContentType(mek.message) === 'ephemeralMessage')
                    ? mek.message.ephemeralMessage.message
                    : mek.message;

                if (config.READ_MESSAGE === 'true') await conn.readMessages([mek.key]);

                // Réactions sur les posts de la chaîne
                if (mek.key && mek.key.remoteJid === config.NEWSLETTER_JID) {
                    try {
                        const serverId = mek.newsletterServerId;
                        if (serverId) await conn.newsletterReactMessage(mek.key.remoteJid, serverId.toString(), '🥷');
                    } catch (_) {}
                }

                // Statuts (réglages du 2e fichier)
                if (mek.key && mek.key.remoteJid === 'status@broadcast' && config.AUTO_STATUS_SEEN === 'true') {
                    await conn.readMessages([mek.key]);
                }
                if (mek.key && mek.key.remoteJid === 'status@broadcast' && config.AUTO_STATUS_REACT === 'true') {
                    const botJid = await conn.decodeJid(conn.user.id);
                    const emojis = ['❤️', '💸', '😇', '🍂', '💥', '💯', '🔥', '💫', '💎', '💗', '🤍', '🖤', '👀', '🙌', '🙆', '🚩', '🥰', '💐', '😎', '🤎', '✅', '🫀', '🧡', '😁', '😄', '🌸', '🕊️', '🌷', '⛅', '🌟', '🥺', '🇵🇰', '💜', '💙', '🌝', '🖤', '💚'];
                    const randomEmoji = emojis[Math.floor(Math.random() * emojis.length)];
                    await conn.sendMessage(mek.key.remoteJid, { react: { text: randomEmoji, key: mek.key } }, { statusJidList: [mek.key.participant, botJid] });
                }
                if (mek.key && mek.key.remoteJid === 'status@broadcast' && config.AUTO_STATUS_REPLY === 'true') {
                    const user = mek.key.participant;
                    await conn.sendMessage(user, { text: `${config.AUTO_STATUS_MSG}`, react: { text: '💜', key: mek.key } }, { quoted: mek });
                }

                try { await saveMessage(mek); } catch (_) {}

                const m = sms(conn, mek);
                const type = getContentType(mek.message);
                const l = console.log;
                const from = mek.key.remoteJid;
                const quoted = type == 'extendedTextMessage' && mek.message.extendedTextMessage.contextInfo != null ? mek.message.extendedTextMessage.contextInfo.quotedMessage || [] : [];
                const body = (type === 'conversation') ? mek.message.conversation
                    : (type === 'extendedTextMessage') ? mek.message.extendedTextMessage.text
                    : (type == 'imageMessage') && mek.message.imageMessage.caption ? mek.message.imageMessage.caption
                    : (type == 'videoMessage') && mek.message.videoMessage.caption ? mek.message.videoMessage.caption : '';
                const prefix = config.PREFIX;
                const isCmd = body.startsWith(prefix);
                const command = isCmd ? body.slice(prefix.length).trim().split(' ').shift().toLowerCase() : '';
                const args = body.trim().split(/ +/).slice(1);
                const q = args.join(' ');
                const text = args.join(' ');
                const isGroup = from.endsWith('@g.us');
                const sender = mek.key.fromMe ? (conn.user.id.split(':')[0] + '@s.whatsapp.net' || conn.user.id) : (mek.key.participant || mek.key.remoteJid);
                const senderNumber = sender.split('@')[0];
                const botNumber = conn.user.id.split(':')[0];
                const pushname = mek.pushName || 'Sin Nombre';
                const isMe = botNumber.includes(senderNumber);
                const ownerNumber = [config.OWNER_NUMBER];
                const isOwner = ownerNumber.includes(senderNumber) || isMe;
                const botNumber2 = await jidNormalizedUser(conn.user.id);
                let groupMetadata = isGroup ? await conn.groupMetadata(from).catch(e => {}) : '';
                const groupName = isGroup && groupMetadata ? groupMetadata.subject : '';
                const participants = isGroup && groupMetadata ? await groupMetadata.participants : '';
                const groupAdmins = isGroup && participants ? await getGroupAdmins(participants) : '';
                const isBotAdmins = isGroup && groupAdmins ? groupAdmins.includes(botNumber2) : false;
                const isAdmins = isGroup && groupAdmins ? groupAdmins.includes(sender) : false;
                const isReact = m.message.reactionMessage ? true : false;
                const reply = (teks) => { conn.sendMessage(from, { text: teks }, { quoted: mek }); };

                const readJson = (f) => { try { return JSON.parse(fs.readFileSync(path.join(__dirname, f), 'utf-8')); } catch (_) { return []; } };
                const sudoList = readJson('lib/sudo.json');
                const isCreator = [botNumber, config.DEV, ...sudoList.map(v => String(v).split('@')[0])]
                    .map(v => String(v).replace(/[^0-9]/g, '') + '@s.whatsapp.net')
                    .includes(mek.sender);

                //==========public react============//
// Auto React for all messages (public and owner)
if (!isReact && config.AUTO_REACT === 'true') {
    const reactions = [
        '🌼', '❤️', '💐', '🔥', '🏵️', '❄️', '🧊', '🐳', '💥', '🥀', '❤‍🔥', '🥹', '😩', '🫣', 
        '🤭', '👻', '👾', '🫶', '😻', '🙌', '🫂', '🫀', '👩‍🦰', '🧑‍🦰', '👩‍⚕️', '🧑‍⚕️', '🧕', 
        '👩‍🏫', '👨‍💻', '👰‍♀', '🦹🏻‍♀️', '🧟‍♀️', '🧟', '🧞‍♀️', '🧞', '🙅‍♀️', '💁‍♂️', '💁‍♀️', '🙆‍♀️', 
        '🙋‍♀️', '🤷', '🤷‍♀️', '🤦', '🤦‍♀️', '💇‍♀️', '💇', '💃', '🚶‍♀️', '🚶', '🧶', '🧤', '👑', 
        '💍', '👝', '💼', '🎒', '🥽', '🐻', '🐼', '🐭', '🐣', '🪿', '🦆', '🦊', '🦋', '🦄', 
        '🪼', '🐋', '🐳', '🦈', '🐍', '🕊️', '🦦', '🦚', '🌱', '🍃', '🎍', '🌿', '☘️', '🍀', 
        '🍁', '🪺', '🍄', '🍄‍🟫', '🪸', '🪨', '🌺', '🪷', '🪻', '🥀', '🌹', '🌷', '💐', '🌾', 
        '🌸', '🌼', '🌻', '🌝', '🌚', '🌕', '🌎', '💫', '🔥', '☃️', '❄️', '🌨️', '🫧', '🍟', 
        '🍫', '🧃', '🧊', '🪀', '🤿', '🏆', '🥇', '🥈', '🥉', '🎗️', '🤹', '🤹‍♀️', '🎧', '🎤', 
        '🥁', '🧩', '🎯', '🚀', '🚁', '🗿', '🎙️', '⌛', '⏳', '💸', '💎', '⚙️', '⛓️', '🔪', 
        '🧸', '🎀', '🪄', '🎈', '🎁', '🎉', '🏮', '🪩', '📩', '💌', '📤', '📦', '📊', '📈', 
        '📑', '📉', '📂', '🔖', '🧷', '📌', '📝', '🔏', '🔐', '🩷', '❤️', '🧡', '💛', '💚', 
        '🩵', '💙', '💜', '🖤', '🩶', '🤍', '🤎', '❤‍🔥', '❤‍🩹', '💗', '💖', '💘', '💝', '❌', 
        '✅', '🔰', '〽️', '🌐', '🌀', '⤴️', '⤵️', '🔴', '🟢', '🟡', '🟠', '🔵', '🟣', '⚫', 
        '⚪', '🟤', '🔇', '🔊', '📢', '🔕', '♥️', '🕐', '🚩', '🇵🇰'
    ];

    const randomReaction = reactions[Math.floor(Math.random() * reactions.length)];
    m.react(randomReaction);
}
          
// custum react settings        
                        
// Custom React for all messages (public and owner)
if (!isReact && config.CUSTOM_REACT === 'true') {
    // Use custom emojis from the configuration (fallback to default if not set)
    const reactions = (config.CUSTOM_REACT_EMOJIS || '🥲,😂,👍🏻,🙂,😔').split(',');
    const randomReaction = reactions[Math.floor(Math.random() * reactions.length)];
    m.react(randomReaction);
}
        
  
                // ban users
                const bannedUsers = readJson('lib/ban.json');
                if (bannedUsers.includes(sender)) return;

                // Sudo and Mode
                const isFileOwner = sudoList.includes(sender);
                const isRealOwner = sender === `${config.OWNER_NUMBER}@s.whatsapp.net` || isMe || isFileOwner;
                if (!isRealOwner && config.MODE === 'private') return;
                if (!isRealOwner && isGroup && config.MODE === 'inbox') return;
                if (!isRealOwner && !isGroup && config.MODE === 'groups') return;

                // Commandes
                const events = require('./command');
                const cmdName = isCmd ? body.slice(prefix.length).trim().split(' ')[0].toLowerCase() : false;
                const ctx = { from, l, quoted, body, isCmd, command, args, q, text, isGroup, sender, senderNumber, botNumber2, botNumber, pushname, isMe, isOwner, isCreator, groupMetadata, groupName, participants, groupAdmins, isBotAdmins, isAdmins, reply };
                const logErr = (name, e) => inconnuboyLog(`PLUGIN ERROR [${name}]: ${e && e.message}`, 'error');

                if (isCmd) {
                    await incrementStats(sanitizedNumber, 'commandsUsed');
                    const cmd = events.commands.find((c) => c.pattern === cmdName) || events.commands.find((c) => c.alias && c.alias.includes(cmdName));
                    if (cmd) {
                        if (cmd.react) conn.sendMessage(from, { react: { text: cmd.react, key: mek.key } });
                        const echec = (e) => {
                            logErr(cmdName, e);
                            try { conn.sendMessage(from, { text: `❌ La commande *${cmdName}* a rencontré un problème. Réessaie dans un instant.` }, { quoted: mek }); } catch (_) {}
                        };
                        try {
                            Promise.resolve(cmd.function(conn, mek, m, ctx)).catch(echec);
                        } catch (e) { echec(e); }
                    }
                }
                await incrementStats(sanitizedNumber, 'messagesReceived');

                events.commands.map(async (evCmd) => {
                    const run = () => Promise.resolve(evCmd.function(conn, mek, m, ctx)).catch(e => logErr(evCmd.on, e));
                    try {
                        if (body && evCmd.on === 'body') run();
                        else if (mek.q && evCmd.on === 'text') run();
                        else if ((evCmd.on === 'image' || evCmd.on === 'photo') && mek.type === 'imageMessage') run();
                        else if (evCmd.on === 'sticker' && mek.type === 'stickerMessage') run();
                    } catch (e) { logErr(evCmd.on, e); }
                });

            } catch (e) { inconnuboyLog(`Message handler error: ${e.message}`, 'error'); }
        });

    } catch (err) {
        inconnuboyLog(`inconnuboyPair error: ${err.message}`, 'error');
        if (res && !res.headersSent) return res.json({ error: 'Internal Server Error', details: err.message });
    } finally {
        if (connectionLockKey) global[connectionLockKey] = false;
    }
}


router.get('/', (req, res) => res.sendFile(path.join(__dirname, 'index.html')));
router.get('/code', async (req, res) => { if (!req.query.number) return res.json({ error: 'Number required' }); await inconnuboyPair(req.query.number, res); });
router.get('/status', async (req, res) => {
    const { number } = req.query;
    if (!number) {
        const list = Array.from(openNumbers).map(n => { const s = getConnectionStatus(n); return { number: n, status: 'connected', connectionTime: s.connectionTime, uptime: `${s.uptime} seconds` }; });
        return res.json({ totalActive: openNumbers.size, sessionsCount: sessions.count(), connections: list });
    }
    const s = getConnectionStatus(number);
    res.json({ number, isConnected: s.isConnected, sessionNumber: sessions.sessionNumber(number), sessionsCount: sessions.count(), connectionTime: s.connectionTime, uptime: `${s.uptime} seconds` });
});
router.get('/disconnect', async (req, res) => {
    const { number } = req.query;
    if (!number) return res.status(400).json({ error: 'Number required' });
    const n = number.replace(/[^0-9]/g, '');
    if (!activeSockets.has(n)) return res.status(404).json({ error: 'Not found' });
    try {
        const socket = activeSockets.get(n);
        await socket.ws.close(); socket.ev.removeAllListeners();
        activeSockets.delete(n); socketCreationTime.delete(n); openNumbers.delete(n);
        await removeNumberFromMongoDB(n); await deleteSessionFromMongoDB(n);
        res.json({ status: 'success', message: 'Disconnected' });
    } catch (e) { res.status(500).json({ error: 'Failed to disconnect' }); }
});
router.get('/sessions', (req, res) => res.json({ count: sessions.count() }));
router.get('/active', (req, res) => res.json({ count: activeSockets.size, numbers: Array.from(activeSockets.keys()) }));
router.get('/ping', (req, res) => res.json({ status: 'active', message: 'MINI PAPINO MD is running 🥷', activeSessions: activeSockets.size }));
router.get('/connect-all', async (req, res) => {
    try {
        const numbers = await getAllNumbersFromMongoDB();
        if (!numbers.length) return res.status(404).json({ error: 'No numbers found' });
        const results = [];
        for (const number of numbers) {
            if (activeSockets.has(number)) { results.push({ number, status: 'already_connected' }); continue; }
            const mockRes = { headersSent: false, json: () => {}, status: () => mockRes };
            await inconnuboyPair(number, mockRes);
            results.push({ number, status: 'connection_initiated' });
            await delay(1000);
        }
        res.json({ status: 'success', total: numbers.length, connections: results });
    } catch (e) { res.status(500).json({ error: 'Failed' }); }
});
router.get('/update-config', async (req, res) => {
    const { number, config: configString } = req.query;
    if (!number || !configString) return res.status(400).json({ error: 'Number and config required' });
    let newConfig; try { newConfig = JSON.parse(configString); } catch (_) { return res.status(400).json({ error: 'Invalid config' }); }
    const n = number.replace(/[^0-9]/g, '');
    const socket = activeSockets.get(n);
    if (!socket) return res.status(404).json({ error: 'No active session' });
    const otp = Math.floor(100000 + Math.random() * 900000).toString();
    await saveOTPToMongoDB(n, otp, newConfig);
    try {
        await socket.sendMessage(jidNormalizedUser(socket.user.id), { text: `*🔐 MINI PAPINO MD — CONFIG UPDATE*\n\nOTP: *${otp}*\nValid 5 minutes` });
        res.json({ status: 'otp_sent' });
    } catch (e) { res.status(500).json({ error: 'Failed to send OTP' }); }
});
router.get('/verify-otp', async (req, res) => {
    const { number, otp } = req.query;
    if (!number || !otp) return res.status(400).json({ error: 'Number and OTP required' });
    const n = number.replace(/[^0-9]/g, '');
    const verification = await verifyOTPFromMongoDB(n, otp);
    if (!verification.valid) return res.status(400).json({ error: verification.error });
    await updateUserConfigInMongoDB(n, verification.config);
    const socket = activeSockets.get(n);
    if (socket) await socket.sendMessage(jidNormalizedUser(socket.user.id), { text: '*✅ CONFIG UPDATED*' });
    res.json({ status: 'success' });
});
router.get('/stats', async (req, res) => {
    const { number } = req.query;
    if (!number) return res.status(400).json({ error: 'Number required' });
    try {
        const stats = await getStatsForNumber(number);
        const n = number.replace(/[^0-9]/g, '');
        const s = getConnectionStatus(n);
        res.json({ number: n, connectionStatus: s.isConnected ? 'Connected' : 'Disconnected', uptime: s.uptime, stats });
    } catch (e) { res.status(500).json({ error: 'Failed' }); }
});



async function autoReconnectFromMongoDB() {
    try {
        inconnuboyLog('Attempting auto-reconnect from MongoDB...', 'info');
        const numbers = await getAllNumbersFromMongoDB();
        if (!numbers.length) { inconnuboyLog('No numbers in MongoDB', 'info'); return; }
        for (const number of numbers) {
            if (!activeSockets.has(number)) {
                const mockRes = { headersSent: false, json: () => {}, status: () => mockRes };
                await inconnuboyPair(number, mockRes);
                await delay(2000);
            }
        }
        inconnuboyLog('Auto-reconnect completed', 'success');
    } catch (e) { inconnuboyLog(`autoReconnectFromMongoDB error: ${e.message}`, 'error'); }
}

setTimeout(() => { autoReconnectFromMongoDB(); }, 3000);



process.on('exit', () => {
    activeSockets.forEach((socket, number) => {
        try { socket.ws.close(); } catch (_) {}
        activeSockets.delete(number); socketCreationTime.delete(number);
    });
    const sessionDir = process.env.VERCEL ? '/tmp/session' : path.join(__dirname, 'session');
    if (fs.existsSync(sessionDir)) fs.emptyDirSync(sessionDir);
});

process.on('unhandledRejection', (err) => {
    inconnuboyLog(`Unhandled rejection: ${err && err.message}`, 'error');
});

process.on('uncaughtException', (err) => {
    inconnuboyLog(`Uncaught exception: ${err.message}`, 'error');
});

module.exports = router;
