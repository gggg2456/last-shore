'use strict';

/* ------------------------------------------------------------------ *
 *  荒岛余生 · The Last Shore
 *  单文件生存游戏 —— 世界、系统与渲染
 * ------------------------------------------------------------------ */

const canvas = document.getElementById('game');
const ctx = canvas.getContext('2d');
const nightCanvas = document.createElement('canvas');
const nctx = nightCanvas.getContext('2d');

const TILE = 32;
const MAP_W = 68;
const MAP_H = 46;
const WORLD_W = MAP_W * TILE;
const WORLD_H = MAP_H * TILE;
const RESCUE_TIME = 180;
const $ = id => document.getElementById(id);

const ISLANDS = [
  {
    key: 'wreck', name: '坠机岛', en: 'WRECK SHORE', seed: 20261103,
    sx: 1, sy: 1, pond: true, hill: false, wreck: true, site: null,
    boars: 4, snakes: 2,
    intro: '机身还在漏油。找帆布修木筏，否则别想离开。'
  },
  {
    key: 'mist', name: '雾林岛', en: 'MISTWOOD', seed: 77123,
    sx: 0.92, sy: 1.07, pond: true, hill: false, wreck: false, site: 'camp',
    boars: 6, snakes: 3, tint: 'rgba(150,183,177,.06)', jungle: 0.13,
    intro: '浓雾弥漫。野猪狂暴。去西岸营地找线圈。'
  },
  {
    key: 'reef', name: '环礁岛', en: 'THE REEF', seed: 99117,
    sx: 1.12, sy: 0.84, pond: false, hill: false, wreck: false, site: 'cave',
    boars: 3, snakes: 7, tint: 'rgba(216,172,108,.05)', sand: 0.045, rock: 0.035,
    intro: '没淡水。毒蛇致命。去东侧海蚀洞拿电池。'
  },
  {
    key: 'cove', name: '沉船湾', en: 'WRECK COVE', seed: 31415,
    sx: 1.16, sy: 0.9, pond: false, hill: false, wreck: false, site: 'fuel',
    boars: 5, snakes: 6, tint: 'rgba(91,132,145,.06)', sand: 0.05, rock: 0.02,
    intro: '货舱全黑。打火把找柴油，小心毒蛇。'
  },
  {
    key: 'ash', name: '火山岛', en: 'ASHFALL', seed: 27182,
    sx: 0.9, sy: 1.02, pond: false, hill: false, wreck: false, site: 'spark',
    boars: 7, snakes: 4, tint: 'rgba(191,91,61,.065)', rock: 0.12, sand: 0.015,
    intro: '酸雨落石。避开红圈，去废墟拿点火模块。'
  },
  {
    key: 'signal', name: '信号岛', en: 'SIGNAL CAY', seed: 55031,
    sx: 0.86, sy: 1.05, pond: true, hill: true, wreck: false, site: null,
    boars: 5, snakes: 3, tint: 'rgba(91,122,148,.055)', rock: 0.065,
    intro: '风暴锁岛。建烽火，死守 180 秒。'
  }
];
const islandCache = new Map();

let VW = 960, VH = 600, DPR = 1;
let map = [];
let reachable = [];
let nodes = [];
let fires = [];
let shelters = [];
let wreck = null;
let hill = null;
let beacon = null;
let dock = null;
let storySites = [];
let enemies = [];
let rocks = [];
let particles = [];
const CAP_BLOOD = 50, CAP_SPLASH = 36, CAP_MIST = 28, CAP_FLOAT = 24;
function capPush(arr, item, cap) { if (arr.length >= cap) arr.shift(); arr.push(item); return arr; }
let walls = [];
let traps = [];
let loreSites = [];
let partSites = [];
let caveEntrance = null;
let caveBack = { x: 0, y: 0 };
let inCave = false;
let caveReturnIsland = 0;
let caveParticles = [];
let seed = 20261103;
let tNow = 0;
let lastTime = performance.now();
let hudLast = 0;
let uiModal = null;
let storyCloseCallback = null;
let invDirty = true;
let currentPrompt = '';
let nodeId = 0;
const keys = new Set();
const camera = { x: 0, y: 0, tx: 0, ty: 0 };

// 界面模式与移动端输入
const MODE_ORDER = ['auto', 'mobile', 'desktop'];
let interfaceMode = 'auto';
try {
  const savedMode = localStorage.getItem('island_mode');
  if (MODE_ORDER.includes(savedMode)) interfaceMode = savedMode;
} catch (e) { /* file:// 或隐私模式下忽略 */ }
const touchInput = { x: 0, y: 0, active: false };
let touchSprint = false;
let joyPointerId = null;
let joystickReset = () => {};

function rand() {
  seed = (seed * 1664525 + 1013904223) >>> 0;
  return seed / 4294967296;
}
function clamp(v, a, b) { return Math.max(a, Math.min(b, v)); }
function dist(x1, y1, x2, y2) { return Math.hypot(x2 - x1, y2 - y1); }
function hash2(x, y) {
  const n = Math.sin(x * 127.1 + y * 311.7) * 43758.5453;
  return n - Math.floor(n);
}
function noise(x, y) {
  const xi = Math.floor(x), yi = Math.floor(y);
  const xf = x - xi, yf = y - yi;
  const u = xf * xf * (3 - 2 * xf);
  const v = yf * yf * (3 - 2 * yf);
  const a = hash2(xi, yi), b = hash2(xi + 1, yi);
  const c = hash2(xi, yi + 1), d = hash2(xi + 1, yi + 1);
  return (a + (b - a) * u) * (1 - v) + (c + (d - c) * u) * v;
}
function fbm(x, y) {
  return noise(x, y) * 0.55 + noise(x * 2.03 + 5, y * 2.03 + 9) * 0.3 + noise(x * 4.1 + 13, y * 4.1 + 3) * 0.15;
}

/* --------------------------- 音效（Web Audio，首次交互后初始化） --------------------------- */

const Sfx = {
  ctx: null,
  master: null,
  ready: false,
  muted: false,
  volume: 0.7,
  bgmMode: '',
  dayGain: null,
  nightGain: null,
  bgmDrum: 0,
  ambient: null,
  ambientGain: null,
  ambientOn: false,

  init() {
    if (this.ready) return;
    const AC = window.AudioContext || window.webkitAudioContext;
    if (!AC) return;
    try {
      this.ctx = new AC();
      this.master = this.ctx.createGain();
      this.master.gain.value = this.muted ? 0 : this.volume;
      this.master.connect(this.ctx.destination);
      this.ready = true;
      this.syncButton();
      if (state.phase === 'playing') this.playOcean();
    } catch (e) {
      this.ready = false;
    }
  },

  resume() {
    try {
      if (this.ctx && this.ctx.state === 'suspended') this.ctx.resume();
    } catch (e) { /* 忽略 */ }
  },

  tone(type, f0, f1, dur, vol) {
    if (!this.ready || this.muted) return;
    try {
      const t = this.ctx.currentTime;
      const osc = this.ctx.createOscillator();
      const gain = this.ctx.createGain();
      osc.type = type;
      osc.frequency.setValueAtTime(f0, t);
      osc.frequency.exponentialRampToValueAtTime(Math.max(20, f1), t + dur);
      gain.gain.setValueAtTime(vol, t);
      gain.gain.exponentialRampToValueAtTime(0.0001, t + dur);
      osc.connect(gain);
      gain.connect(this.master);
      osc.start(t);
      osc.stop(t + dur + 0.03);
    } catch (e) { /* 忽略 */ }
  },

  chop() { this.tone('triangle', 150, 40, 0.1, 0.35); },
  hurt() { this.tone('sawtooth', 300, 100, 0.2, 0.3); },
  playItem() { this.tone('sine', 600, 1200, 0.15, 0.28); },
  savageCry() { this.tone('sawtooth', 520, 170, 0.35, 0.15); },
  pant() { this.tone('sawtooth', 120, 60, 0.42, 0.13); },
  heartbeat() { this.tone('sine', 64, 38, 0.14, 0.32); },
  alarm() {
    this.tone('square', 880, 440, 0.45, 0.2);
    setTimeout(() => this.tone('square', 880, 440, 0.45, 0.2), 520);
  },

  playOcean() {
    if (!this.ready || this.ocean || this.muted) return;
    try {
      const ctx = this.ctx;
      const len = Math.floor(ctx.sampleRate * 4);
      const buf = ctx.createBuffer(1, len, ctx.sampleRate);
      const d = buf.getChannelData(0);
      let last = 0;
      for (let i = 0; i < len; i++) {
        last = (last + (Math.random() * 2 - 1) * 0.08) * 0.996;
        d[i] = last;
      }
      const src = ctx.createBufferSource();
      src.buffer = buf;
      src.loop = true;
      const lp = ctx.createBiquadFilter();
      lp.type = 'lowpass';
      lp.frequency.value = 140;
      const g = ctx.createGain();
      g.gain.value = 0.02;
      src.connect(lp); lp.connect(g); g.connect(this.master);
      const lfo = ctx.createOscillator();
      lfo.frequency.value = 0.09;
      const lfoGain = ctx.createGain();
      lfoGain.gain.value = 0.012;
      lfo.connect(lfoGain); lfoGain.connect(g.gain);
      src.start(); lfo.start();
      this.ocean = src;
      this.oceanGain = g;
      this.oceanLfo = lfo;
    } catch (e) { this.ocean = null; }
  },

  stopOcean() {
    if (!this.ocean) return;
    try { this.ocean.stop(); this.oceanLfo.stop(); } catch (e) { /* 忽略 */ }
    this.ocean = null;
    this.oceanGain = null;
    this.oceanLfo = null;
  },

  bgmStart() {
    if (!this.ready || this.dayGain) return;
    try {
      const ctx = this.ctx;
      const day = ctx.createGain(); day.gain.value = 0;
      const night = ctx.createGain(); night.gain.value = 0;
      day.connect(this.master);
      night.connect(this.master);
      [130.8, 164.8, 196].forEach((f, i) => {
        const o = ctx.createOscillator();
        o.type = 'sine';
        o.frequency.value = f;
        const g = ctx.createGain();
        g.gain.value = 0.22 / (i + 1);
        o.connect(g); g.connect(day);
        o.start();
      });
      const ns = ctx.createOscillator();
      ns.type = 'sawtooth';
      ns.frequency.value = 55;
      const lp = ctx.createBiquadFilter();
      lp.type = 'lowpass';
      lp.frequency.value = 180;
      const lfo = ctx.createOscillator();
      lfo.frequency.value = 0.13;
      const lfoGain = ctx.createGain();
      lfoGain.gain.value = 0.008;
      lfo.connect(lfoGain);
      lfoGain.connect(night.gain);
      ns.connect(lp); lp.connect(night);
      ns.start(); lfo.start();
      this.dayGain = day;
      this.nightGain = night;
    } catch (e) {
      this.dayGain = null;
    }
  },

  setBgm(mode) {
    if (!this.dayGain || mode === this.bgmMode) return;
    this.bgmMode = mode;
    try {
      const t = this.ctx.currentTime;
      const dayLevel = mode === 'day' ? 0.02 : 0;
      const nightLevel = mode === 'night' || mode === 'combat' ? 0.024 : 0;
      this.dayGain.gain.setTargetAtTime(dayLevel, t, 0.8);
      this.nightGain.gain.setTargetAtTime(nightLevel, t, 0.8);
    } catch (e) { /* 忽略 */ }
  },

  updateBgm(dt) {
    this.bgmDrum = Math.max(0, (this.bgmDrum || 0) - dt);
    if (!this.ready || this.muted) { this.setBgm('off'); return; }
    if (!this.dayGain) this.bgmStart();
    if (state.phase === 'end' || state.phase === 'menu') { this.setBgm('off'); return; }
    let near = Infinity;
    for (const e of enemies) {
      if (e.dead) continue;
      const d = Math.hypot(e.x - state.player.x, e.y - state.player.y);
      if (d < near) near = d;
    }
    const night = isNight();
    if (near < 300 && state.phase === 'playing') {
      this.setBgm('combat');
      if (this.bgmDrum <= 0) {
        this.bgmDrum = clamp(near / 300, 0.28, 1) * 0.9;
        this.tone('sine', 72, 44, 0.14, 0.22);
      }
    } else {
      this.setBgm(night ? 'night' : 'day');
    }
  },

  setVolume(v) {
    this.volume = Math.max(0, Math.min(1, Number(v) || 0));
    try {
      if (this.master) this.master.gain.value = this.muted ? 0 : this.volume;
    } catch (e) { /* 忽略 */ }
    try { localStorage.setItem('island_volume', String(this.volume)); } catch (e) { /* 忽略 */ }
    const slider = document.getElementById('volSlider');
    if (slider) slider.value = String(Math.round(this.volume * 100));
  },

  ambientStart() {
    if (!this.ready || this.ambient) return;
    try {
      const ctx = this.ctx;
      const len = Math.floor(ctx.sampleRate * 2);
      const buf = ctx.createBuffer(1, len, ctx.sampleRate);
      const data = buf.getChannelData(0);
      for (let i = 0; i < len; i++) data[i] = Math.random() * 2 - 1;
      const src = ctx.createBufferSource();
      src.buffer = buf;
      src.loop = true;
      const lp = ctx.createBiquadFilter();
      lp.type = 'lowpass';
      lp.frequency.value = 400;
      const g = ctx.createGain();
      g.gain.value = 0;
      src.connect(lp);
      lp.connect(g);
      g.connect(this.master);
      src.start();
      g.gain.setTargetAtTime(0.05, ctx.currentTime, 0.25);
      this.ambient = src;
      this.ambientGain = g;
    } catch (e) { this.ambient = null; }
  },

  ambientStop() {
    if (!this.ambient) return;
    const src = this.ambient;
    const g = this.ambientGain;
    this.ambient = null;
    this.ambientGain = null;
    try {
      g.gain.setTargetAtTime(0, this.ctx.currentTime, 0.18);
      setTimeout(() => { try { src.stop(); } catch (e) { /* 已停 */ } }, 600);
    } catch (e) { /* 忽略 */ }
  },

  ambientTick(on) {
    if (!this.ready) return;
    if (on && !this.ambientOn) {
      this.ambientOn = true;
      this.ambientStart();
    } else if (!on && this.ambientOn) {
      this.ambientOn = false;
      this.ambientStop();
    }
  },

  toggleMute() {
    this.setMuted(!this.muted);
  },

  setMuted(m) {
    this.muted = !!m;
    try {
      if (this.master) this.master.gain.value = this.muted ? 0 : this.volume;
    } catch (e) { /* 忽略 */ }
    if (this.muted) {
      this.ambientStop();
      this.ambientOn = false;
      this.stopOcean();
    } else if (state.phase === 'playing') {
      this.playOcean();
    }
    try { localStorage.setItem('island_muted', this.muted ? '1' : '0'); } catch (e) { /* 忽略 */ }
    this.syncButton();
  },

  syncButton() {
    const btn = document.getElementById('muteBtn');
    if (!btn) return;
    btn.textContent = this.muted ? '🔇' : '🔊';
    btn.title = this.muted ? '音效已静音' : '音效已开启';
    btn.classList.toggle('off', this.muted);
  }
};
try { Sfx.muted = localStorage.getItem('island_muted') === '1'; } catch (e) { /* 忽略 */ }
try {
  const v = parseFloat(localStorage.getItem('island_volume'));
  if (v >= 0 && v <= 1) Sfx.volume = v;
} catch (e) { /* 忽略 */ }

/* --------------------------- 状态数据 --------------------------- */

const state = {
  phase: 'menu',
  gameTime: 0,
  day: 1,
  clock: 8 * 60,
  weather: 'clear',
  weatherTimer: 95,
  flash: 0,
  player: { x: 0, y: 0, dir: -Math.PI / 2, moving: false, walk: 0 },
  maxHealth: 100,
  stats: { health: 100, hunger: 88, thirst: 82, energy: 100, warmth: 100 },
  inv: { wood: 0, stone: 0, fiber: 0, coconut: 1, berries: 2, fish: 0, cookedFish: 0, meat: 0, cookedMeat: 0, herb: 0, water: 0, cleanWater: 0, blackbox: 0, coil: 0, battery: 0, fuel: 0, spark: 0 },
  tools: { axe: false, spear: false, waterskin: false, torch: false },
  // 工具耐久：用坏后 tools[id] 置 false，需要重新制作。crafted 记录"曾经做过"，避免任务回退。
  toolDur: { axe: 0, spear: 0, waterskin: 0 },
  toolMaxDur: { axe: 100, spear: 120, waterskin: 80 },
  crafted: { axe: false, spear: false, waterskin: false },
  lore: {},
  storyNodes: {},
  story: { blackbox: false, coil: false, battery: false, fuel: false, spark: false, camp: false, cave: false, radio: false, raftFixed: false, spareBox: false },
  achievements: {},
  runAchv: {},
  currentIsland: 0,
  sailTarget: 0,
  sailProgress: 0,
  sailSpeed: 0,
  visited: [true, false, false, false, false, false],
  totalWood: 0,
  sick: false,
  poison: 0,
  fracture: false,
  suffocate: false,
  cargoTimer: 0,
  rockTimer: 15,
  sanityTimer: 0,
  sanityOn: false,
  heartbeatT: 0,
  nightRaidDay: 0,
  escapeMode: false,
  escapeTimer: 0,
  hellMode: false,
  hellSpawnT: 0,
  sailEmergency: false,
  endingChoice: null,
  resting: false,
  hillFound: false,
  hurt: 0,
  invuln: 0,
  attackCd: 0,
  shake: 0,
  bleed: 0,
  nightWave: 0,
  beaconWave: 0,
  kills: 0,
  totalWoodGathered: 0,
  totalFishCaught: 0,
  totalDays: 0,
  saveTimer: 0,
  fishCd: 0,
  floats: [],
  warnings: {},
  rescued: false
};


const STORY_DB = {
  wreck: {
    name: '坠机岛', main: [
      { id: 'wreck_cockpit', title: '断裂的驾驶舱', carrier: '录音笔，里面有巨大的电流杂音', text: '滋滋……它撞烂了……好多血……那东西不是人，它不是人！别去后舱，操，别开那扇门……' },
      { id: 'wreck_cargo', title: '货舱铁皮箱', carrier: '夹在防弹衣里的纸条，字迹极度潦草', text: '防弹衣……哈哈，防弹衣有什么用？防得住子弹防得住它们吗？我们到底运了什么……' }
    ],
    lore: [
      { id: 'wreck_diary', title: '乘客日记', carrier: '撕下来的登机牌背面', text: '好饿。好渴。他们都在哭。我咬破了自己的嘴唇，血腥味让我稍微清醒了一点。门外的动静停了，还是……它们进来了？' }
    ]
  },
  mist: {
    name: '雾林岛', main: [
      { id: 'mist_camp', title: '废弃营地', carrier: '一本被水泡烂的巡逻日志', text: '第几天了？不知道。补给早就空了。昨天吃了点苔藓，肚子疼得要命。老李出去找水，没回来。我听见林子里有骨头断裂的声音……' },
      { id: 'mist_altar', title: '林间血祭', carrier: '骨堆旁刻在树皮上的字，用了很大力气', text: '别拿！线圈在中间……别拿！它们在看……它们一直在看……我的腿没了，跑不掉了。谁拿谁死。' }
    ],
    lore: [
      { id: 'mist_letter', title: '守岛人的便签', carrier: '烂帐篷里的一张纸条', text: '疯狗。全都是疯狗。他们长毛，吃人。把火点上，别让火灭了。别让它们靠近。' }
    ]
  },
  reef: {
    name: '环礁岛', main: [
      { id: 'reef_shallow', title: '退潮的礁石', carrier: '防水袋里的半张海图，上面有血手印', text: '电池在洞里……我进不去，水太冷了。腿被石头卡住，自己掰断了才爬出来。拿到电池的人，求求你，把海图带出去……' },
      { id: 'reef_cave', title: '海蚀洞深处', carrier: '刻在电池外壳上的划痕', text: '滋滋声……不是无线电。是它们发出的声音。它们在学人说话。别回应……别回应……' }
    ],
    lore: [
      { id: 'reef_mural', title: '洞窟壁画', carrier: '洞穴深处的岩画，颜料像是干涸的血液', text: '画里的人被黑水吞了。长出了好多手。它们在膜拜那个大黑影。我画下来是因为，我看到它们里，有个穿着我衣服的人。' }
    ]
  },
  cove: {
    name: '沉船湾', main: [
      { id: 'cove_bridge', title: '倾斜的驾驶室', carrier: '生锈的航海日志，最后几页被强行撕掉', text: '底舱有声音。我锁了门。它们说‘放我们出去’。那是人的声音……但我知道那不是人。钥匙我吞了，谁也别想开。' },
      { id: 'cove_hold', title: '底层货舱', carrier: '货单背面，用炭笔写的遗书', text: '没救了。整个底舱都是它们的地盘。我躲在油箱后面，听着它们啃骨头的吧唧声。拿走吧，柴油给你，活下去。' }
    ],
    lore: [
      { id: 'cove_curse', title: '水手的字', carrier: '舱壁上的血字，高度极低，像是爬着写的', text: '光……别关灯。它们怕光。可是灯没电了。救命救命救命救命救命救命。' }
    ]
  },
  ash: {
    name: '火山岛', main: [
      { id: 'ash_station', title: '坍塌的观测站', carrier: '烧了一半的笔记本', text: '没时间了。火山在响。它们疯了……比之前更疯。拿上那东西（模块）赶紧跑，这辈子别再回来……' },
      { id: 'ash_tunnel', title: '高温的隧道', carrier: '地上用血划出来的土印', text: '好热。好渴。我听到我妈在叫我回家。我不行了，想睡一觉。' }
    ],
    lore: [
      { id: 'ash_log', title: '日记', carrier: '扯烂的几页纸', text: '哮喘犯了。药没了。肺里像有火在烧。如果谁看到，出去之后，不要告诉任何人这里的真相。让他们当个普通人。' }
    ]
  },
  signal: {
    name: '信号岛', main: [
      { id: 'signal_letter', title: '悬崖边的信', carrier: '白骨手里死死攥着的纸条', text: '修不好……怎么都修不好。它们每天晚上都在拆我的东西。没希望了，下辈子别来这个鬼地方。' },
      { id: 'signal_tower', title: '残破的气象塔', carrier: '机器屏幕上闪烁的电子字', text: '接通了。谁在听？谁都行。来救我……或者来给我收尸。' }
    ],
    lore: []
  }
};
const STORY_ORDER = ['wreck', 'mist', 'reef', 'cove', 'ash', 'signal'];

const LORE_INDEX = (() => {
  const map = {};
  STORY_ORDER.forEach(k => {
    STORY_DB[k].main.forEach(e => { map[e.id] = e; });
    STORY_DB[k].lore.forEach(e => { map[e.id] = e; });
  });
  return map;
})();

const ITEMS = {
  wood:      { name: '木材', icon: '🪵', desc: '基础材料。' },
  stone:     { name: '石块', icon: '🪨', desc: '垒灶、做工具。' },
  fiber:     { name: '植物纤维', icon: '🌾', desc: '搓绳、扎东西。' },
  coconut:   { name: '椰子', icon: '🥥', desc: '安全的水和食物。' },
  berries:   { name: '浆果', icon: '🍓', desc: '少量充饥。' },
  fish:      { name: '生鱼', icon: '🐟', desc: '生吃会病。火边烤熟。' },
  cookedFish:{ name: '烤鱼', icon: '🍢', desc: '熟食。' },
  meat:      { name: '野猪肉', icon: '🥩', desc: '生肉。火边烤熟。' },
  cookedMeat:{ name: '烤肉', icon: '🍖', desc: '饱腹、回血。' },
  herb:      { name: '草药', icon: '🌿', desc: '解毒、止血、回血。' },
  water:     { name: '生水', icon: '💧', desc: '生喝会病。火边烧开。' },
  cleanWater:{ name: '净水', icon: '🫧', desc: '干净的水。' },
  canvas:    { name: '帆布', icon: '⛵', desc: '修木筏用。' },
  tea:       { name: '提神茶', icon: '🍵', desc: '喝下后恢复体力并有短暂加速。' },
  splint:    { name: '夹板', icon: '🪵', desc: '固定断骨，解除骨折。' },
  blackbox:  { name: '黑匣子', icon: '🎙️', desc: '旧呼救频率。' },
  coil:      { name: '铜线圈', icon: '🧲', desc: '旧电台线圈。' },
  battery:   { name: '蓄电池', icon: '🔋', desc: '还有一点电。' },
  fuel:      { name: '柴油', icon: '🛢️', desc: '烽火发电机用。' },
  spark:     { name: '点火模块', icon: '⚡', desc: '无线电脉冲。' }
};

const FOOD = {
  coconut:   { hunger: 10, thirst: 20 },
  berries:   { hunger: 10, thirst: 2 },
  fish:      { hunger: 18, thirst: 0 },
  cookedFish:{ hunger: 34, thirst: 2 },
  meat:      { hunger: 20, thirst: 0 },
  cookedMeat:{ hunger: 42, thirst: 2 },
  water:     { hunger: 0, thirst: 27 },
  cleanWater:{ hunger: 0, thirst: 36 }
};

const NODE_DEFS = {
  palm:      { name: '椰子树', verb: '采摘', uses: 3, regrow: 180, energy: 4 },
  tree:      { name: '丛林树', verb: '砍伐', uses: 2, regrow: 240, energy: 5 },
  bush:      { name: '浆果丛', verb: '采摘', uses: 3, regrow: 143, energy: 2 },
  rock:      { name: '岩石', verb: '敲碎', uses: 3, regrow: 200, energy: 7 },
  driftwood: { name: '漂流木', verb: '拾取', uses: 1, regrow: 0, energy: 2 },
  herb:      { name: '草药', verb: '采集', uses: 1, regrow: 195, energy: 1 }
};

const RECIPES = [
  { id: 'axe', name: '石斧', icon: '🪓', kind: '工具', desc: '砍树必备。会损坏。', cost: { wood: 3, stone: 2, fiber: 1 }, once: true },
  { id: 'spear', name: '长矛', icon: '🔱', kind: '工具', desc: '叉鱼、防身。会损坏。', cost: { wood: 2, stone: 1, fiber: 2 }, once: true },
  { id: 'waterskin', name: '水囊', icon: '🧴', kind: '容器', desc: '装生水带走。会磨损。', cost: { fiber: 3, coconut: 2 }, once: true },
  { id: 'torch', name: '火把', icon: '🕯️', kind: '工具', desc: '照亮货舱。', cost: { wood: 2, fiber: 1 }, once: true },
  { id: 'tea', name: '提神茶', icon: '🍵', kind: '饮品', desc: '体力 +40，15 秒移速 +20%。需篝火。', cost: { water: 1, herb: 1 } },
  { id: 'splint', name: '夹板', icon: '🪵', kind: '药品', desc: '木材+纤维捆成，能接断骨。', cost: { wood: 2, fiber: 3 } },
  { id: 'wall', name: '木栅栏', icon: '🧱', kind: '建筑', desc: '阻挡野兽与野人。', cost: { wood: 4, fiber: 2 } },
  { id: 'trap', name: '尖刺陷阱', icon: '🪤', kind: '建筑', desc: '踩中扣 3 血并眩晕。', cost: { wood: 3, fiber: 4 } },
  { id: 'campfire', name: '篝火', icon: '🔥', kind: '建筑', desc: '取暖、烤肉。耗柴。', cost: { wood: 8, stone: 5 } },
  { id: 'shelter', name: '庇护所', icon: '⛺', kind: '建筑', desc: '过夜用。', cost: { wood: 12, fiber: 8 } },
  { id: 'beacon', name: '无线电烽火台', icon: '🗼', kind: '求救', desc: '部件齐了，上高地。', cost: { wood: 9, stone: 5, fiber: 3 } }
];

const TOOL_NAMES = { axe: '石斧', spear: '长矛', waterskin: '水囊' };
// 每次使用消耗的耐久：砍树 2 / 长矛攻击 3 / 叉鱼 2 / 水囊取水 4
const TOOL_WEAR = { chop: 2, attack: 3, fish: 2, fill: 4 };

const QUESTS = [
  { id: 'wreck', text: '搜索残骸，取回黑匣子', test: () => state.story.blackbox },
  { id: 'wood', text: '收集 5 份木材', test: () => state.totalWood >= 5 },
  { id: 'axe', text: '制作一把石斧', test: () => state.crafted.axe || state.tools.axe },
  { id: 'fire', text: '点燃一堆篝火', test: () => fires.some(f => f.fuel > 0) },
  { id: 'camp', text: '在雾林岛调查旧营地', test: () => state.story.coil },
  { id: 'cave', text: '在环礁岛搜索海蚀洞', test: () => state.story.battery },
  { id: 'fuel', text: '在沉船湾货舱取柴油', test: () => state.story.fuel },
  { id: 'spark', text: '在火山岛取点火模块', test: () => state.story.spark },
  { id: 'radio', text: '在信号岛高地组装无线电', test: () => state.story.radio },
  { id: 'rescue', text: '守住烽火直到救援抵达', test: () => state.rescued }
];

const WEATHERS = {
  clear:  { name: '晴朗', icon: '☀' },
  cloudy: { name: '多云', icon: '☁' },
  rain:   { name: '降雨', icon: '🌧' },
  storm:  { name: '风暴', icon: '⛈' }
};

/* --------------------------- 世界生成 --------------------------- */

function generateWorld(islandIndex = 0) {
  const profile = ISLANDS[islandIndex] || ISLANDS[0];
  seed = profile.seed;
  map = [];
  nodes = [];
  fires = [];
  shelters = [];
  enemies = [];
  walls = [];
  traps = [];
  loreSites = [];
  caveEntrance = null;
  partSites = [];
  inCave = false;
  caveParticles = [];
  rocks = [];
  state.rockTimer = 15;
  wreck = null;
  hill = null;
  beacon = null;
  dock = null;
  storySites = [];
  state.currentIsland = islandIndex;
  const cx = MAP_W / 2, cy = MAP_H / 2;
  const shapeX = profile.sx || 1;
  const shapeY = profile.sy || 1;

  for (let y = 0; y < MAP_H; y++) {
    const row = [];
    for (let x = 0; x < MAP_W; x++) {
      const nx = (x - cx) / (26.5 * shapeX);
      const ny = (y - cy) / (15.8 * shapeY);
      const ang = Math.atan2(ny, nx);
      const coast = 1 + 0.08 * Math.sin(3 * ang + 1.2) + 0.05 * Math.sin(5 * ang + 2.3) + 0.032 * Math.sin(8 * ang + 0.4);
      const d = Math.hypot(nx, ny) * (1 + 0.10 * (fbm(x * 0.21, y * 0.21) - 0.5));
      let type;
      const sandEdge = 0.085 + (profile.sand || 0);
      const rockBias = profile.rock || 0;
      if (d > coast + 0.13) type = 'deep';
      else if (d > coast) type = 'shallow';
      else if (d > coast - sandEdge) type = 'sand';
      else {
        const inland = 1 - d / coast;
        const n = fbm(x * 0.16 + 7.2, y * 0.16 + 13.7);
        if (inland > 0.70 - rockBias && n > 0.47 - rockBias * 0.7) type = 'rock';
        else if (inland > 0.34 - (profile.jungle || 0)) type = 'jungle';
        else type = 'grass';
      }
      const solid = type === 'deep' || type === 'shallow' || type === 'rock';
      row.push({ type, solid, v: hash2(x, y), hill: false });
    }
    map.push(row);
  }

  // 岛内淡水池塘（环礁岛没有淡水）
  if (profile.pond) {
    const pondX = cx + 7, pondY = cy - 2;
    for (let y = 0; y < MAP_H; y++) for (let x = 0; x < MAP_W; x++) {
      const t = map[y][x];
      if (t.solid || t.type === 'sand') continue;
      const dd = Math.pow((x - pondX) / 3.4, 2) + Math.pow((y - pondY) / 2.5, 2);
      if (dd < 1) {
        t.type = 'pond';
        t.solid = true;
        t.pond = true;
      }
    }
  }

  // 出生点：南部沙滩
  let spawnTile = null;
  for (let y = MAP_H - 3; y >= cy && !spawnTile; y--) {
    let best = null, bd = 99;
    for (let x = 2; x < MAP_W - 2; x++) {
      const t = map[y][x];
      if (!t.solid && (t.type === 'sand' || t.type === 'grass') && Math.abs(x - cx) < bd) {
        bd = Math.abs(x - cx);
        best = { x, y };
      }
    }
    if (best) spawnTile = best;
  }
  if (!spawnTile) spawnTile = { x: Math.floor(cx), y: Math.floor(cy) };
  const spawn = { tx: spawnTile.x, ty: spawnTile.y, x: (spawnTile.x + 0.5) * TILE, y: (spawnTile.y + 0.5) * TILE };

  // 连通区域
  reachable = [];
  const seen = new Set();
  const queue = [[spawn.tx, spawn.ty]];
  seen.add(spawn.tx + ',' + spawn.ty);
  while (queue.length) {
    const [x, y] = queue.shift();
    reachable.push({ x, y });
    for (const [dx, dy] of [[1, 0], [-1, 0], [0, 1], [0, -1]]) {
      const nx2 = x + dx, ny2 = y + dy;
      if (nx2 < 0 || ny2 < 0 || nx2 >= MAP_W || ny2 >= MAP_H) continue;
      const k = nx2 + ',' + ny2;
      if (seen.has(k) || map[ny2][nx2].solid) continue;
      seen.add(k);
      queue.push([nx2, ny2]);
    }
  }

  // 信号高地（只有最后的信号岛有）
  if (profile.hill) {
    const targetX = cx - 3, targetY = cy - 9;
    let bestHill = null, bestScore = Infinity;
    for (const r of reachable) {
      if (r.x < 5 || r.y < 5 || r.x > MAP_W - 6 || r.y > MAP_H - 6) continue;
      if (map[r.y][r.x].solid || map[r.y][r.x].type === 'pond') continue;
      const score = Math.hypot(r.x - targetX, r.y - targetY) + (r.y > cy ? 8 : 0);
      if (score < bestScore) { bestScore = score; bestHill = r; }
    }
    if (bestHill) {
      hill = { tx: bestHill.x, ty: bestHill.y, x: (bestHill.x + 0.5) * TILE, y: (bestHill.y + 0.5) * TILE };
      map[bestHill.y][bestHill.x].hill = true;
    }
  }

  const occupied = new Set();
  function addNode(type, tx, ty) {
    const key = tx + ',' + ty;
    if (occupied.has(key)) return false;
    if (tx < 0 || ty < 0 || tx >= MAP_W || ty >= MAP_H) return false;
    const t = map[ty][tx];
    if (t.solid) return false;
    const def = NODE_DEFS[type];
    nodes.push({
      id: ++nodeId, type, tx, ty,
      x: tx * TILE + TILE / 2 + (rand() - 0.5) * 14,
      y: ty * TILE + TILE / 2 + (rand() - 0.5) * 10,
      uses: def.uses, maxUses: def.uses, regrowAt: 0,
      phase: rand() * 6.28
    });
    occupied.add(key);
    return true;
  }

  for (const r of reachable) {
    const t = map[r.y][r.x];
    if (t.hill) continue;
    if (dist((r.x + 0.5) * TILE, (r.y + 0.5) * TILE, spawn.x, spawn.y) < 42) continue;
    const roll = rand();
    if (t.type === 'sand') {
      if (roll < 0.0288) addNode('palm', r.x, r.y);
      else if (roll < 0.036) addNode('bush', r.x, r.y);
      else if (roll < 0.046) addNode('driftwood', r.x, r.y);
    } else if (t.type === 'grass') {
      if (roll < 0.0108) addNode('palm', r.x, r.y);
      else if (roll < 0.045) addNode('bush', r.x, r.y);
      else if (roll < 0.062) addNode('herb', r.x, r.y);
      else if (roll < 0.0716) addNode('rock', r.x, r.y);
    } else if (t.type === 'jungle') {
      if (roll < 0.069) addNode('tree', r.x, r.y);
      else if (roll < 0.0912) addNode('bush', r.x, r.y);
      else if (roll < 0.1152) addNode('herb', r.x, r.y);
      else if (roll < 0.1236) addNode('rock', r.x, r.y);
    }
  }

  // 保证营地与高地附近有基础资源
  function ensureNear(type, ax, ay, rad, count) {
    for (let i = 0; i < count; i++) {
      const cands = reachable
        .filter(r => !occupied.has(r.x + ',' + r.y) && !map[r.y][r.x].hill && dist((r.x + 0.5) * TILE, (r.y + 0.5) * TILE, ax, ay) < rad * TILE)
        .sort(() => rand() - 0.5);
      if (cands[0]) addNode(type, cands[0].x, cands[0].y);
    }
  }
  ensureNear('palm', spawn.x, spawn.y, 7, 4);
  ensureNear('rock', spawn.x, spawn.y, 7, 2);
  ensureNear('bush', spawn.x, spawn.y, 6, 2);
  if (hill) {
    ensureNear('palm', hill.x, hill.y, 8, 5);
    ensureNear('rock', hill.x, hill.y, 8, 3);
    ensureNear('bush', hill.x, hill.y, 7, 2);
  }

  // 飞机残骸（只出现在坠机岛）
  if (profile.wreck) {
    let wreckTile = null, wd = Infinity;
    for (const r of reachable) {
      const d2 = Math.hypot(r.x - spawn.tx - 2.5, r.y - spawn.ty - 0.5);
      if (d2 < wd && dist((r.x + 0.5) * TILE, (r.y + 0.5) * TILE, spawn.x, spawn.y) < 130 && !map[r.y][r.x].solid) {
        wd = d2;
        wreckTile = r;
      }
    }
    if (wreckTile) {
      wreck = {
        x: (wreckTile.x + 0.5) * TILE,
        y: (wreckTile.y + 0.5) * TILE,
        looted: false
      };
    } else {
      wreck = { x: spawn.x + 70, y: spawn.y - 12, looted: false };
    }
  }

  // 主线节点：每岛 2 个（雾林/火山的第二个在冰洞）；零件点单独存在，读齐才可拿
  const mainKey = profile.key;
  const mains = STORY_DB[mainKey].main;
  const caveIsland = mainKey === 'mist' || mainKey === 'ash';
  const pickSpot = (minD, avoid) => {
    for (let tries = 0; tries < 240; tries++) {
      const r = reachable[Math.floor(rand() * reachable.length)];
      if (!r) continue;
      const t = map[r.y][r.x];
      if (!t || t.solid || t.type === 'pond') continue;
      const px = (r.x + 0.5) * TILE, py = (r.y + 0.5) * TILE;
      if (dist(px, py, spawn.x, spawn.y) < minD) continue;
      if (avoid && dist(px, py, avoid.x, avoid.y) < 140) continue;
      if (storySites.some(s => dist(px, py, s.x, s.y) < 120)) continue;
      if (hill && dist(px, py, hill.x, hill.y) < 130) continue;
      if (wreck && dist(px, py, wreck.x, wreck.y) < 90) continue;
      return { x: px, y: py };
    }
    return null;
  };
  const MAIN_KIND = { wreck: 'wreck', mist: 'camp', reef: 'cave', cove: 'fuel', ash: 'spark', signal: 'spark' };
  const addStoryNode = (entry, spot) => storySites.push({
    id: entry.id, islandKey: mainKey, name: entry.title, kind: MAIN_KIND[mainKey] || 'camp',
    title: entry.title, carrier: entry.carrier, text: entry.text,
    x: spot.x, y: spot.y, found: false
  });
  const PART_ITEM = { wreck: 'blackbox', mist: 'coil', reef: 'battery', cove: 'fuel', ash: 'spark' };

  if (mainKey === 'signal') {
    const s1 = pickSpot(200);
    if (s1) addStoryNode(mains[0], s1);
  } else if (caveIsland) {
    const s1 = pickSpot(170);
    if (s1) addStoryNode(mains[0], s1);
    const c1 = pickSpot(200, s1);
    if (c1) caveEntrance = { x: c1.x, y: c1.y, key: mainKey, siteId: mains[1].id };
  } else {
    const s1 = pickSpot(150);
    if (s1) addStoryNode(mains[0], s1);
    const s2 = pickSpot(170, s1);
    if (s2) addStoryNode(mains[1], s2);
    const base = s2 || s1;
    if (base) {
      let px = base.x + 30, py = base.y + 26;
      if (!walkableAt(px, py)) { px = base.x; py = base.y + 30; }
      if (!walkableAt(px, py)) { px = base.x; py = base.y; }
      partSites.push({ id: mainKey + '_part', item: PART_ITEM[mainKey], x: px, y: py, islandKey: mainKey, taken: false });
    }
  }

  // 每个岛南岸都有一只可以出海的木筏
  const dockCandidates = reachable.filter(r => {
    const t = map[r.y][r.x];
    if (t.solid || t.type === 'pond') return false;
    const px = (r.x + 0.5) * TILE, py = (r.y + 0.5) * TILE;
    const d = dist(px, py, spawn.x, spawn.y);
    if (d < 70 || d > 190) return false;
    if (storySites.some(s => dist(px, py, s.x, s.y) < 100)) return false;
    return true;
  });
  dockCandidates.sort((a, b) => {
    const ay = (a.y + 0.5) * TILE, by = (b.y + 0.5) * TILE;
    return (by - ay) || (Math.abs(a.x - spawn.tx) - Math.abs(b.x - spawn.tx));
  });
  if (dockCandidates[0]) {
    dock = {
      x: (dockCandidates[0].x + 0.5) * TILE,
      y: (dockCandidates[0].y + 0.5) * TILE
    };
  } else {
    dock = { x: spawn.x + 42, y: spawn.y };
  }

  // 暗线档案：每座岛 2 份，散落在可走地块
  const loreDefs = (STORY_DB[profile.key] || { lore: [] }).lore || [];
  loreDefs.forEach(entry => {
    for (let tries = 0; tries < 80; tries++) {
      const t = reachable[Math.floor(rand() * reachable.length)];
      if (!t) continue;
      const px = (t.x + 0.5) * TILE, py = (t.y + 0.5) * TILE;
      if (map[t.y][t.x].solid) continue;
      if (dist(px, py, spawn.x, spawn.y) < 140) continue;
      if (loreSites.some(l => dist(l.x, l.y, px, py) < 90)) continue;
      loreSites.push({ id: entry.id, title: entry.title, text: entry.text, x: px, y: py, got: !!state.lore[entry.id] });
      break;
    }
  });

  spawnEnemies(spawn);

  state.player.x = spawn.x;
  state.player.y = spawn.y;
  camera.x = clamp(spawn.x - VW / 2, 0, Math.max(0, WORLD_W - VW));
  camera.y = clamp(spawn.y - VH / 2, 0, Math.max(0, WORLD_H - VH));
  camera.tx = camera.x;
  camera.ty = camera.y;
}

const ENEMY_DEFS = {
  boar:  { name: '野猪', hp: 4, speed: 86, aggro: 220, damage: 16, radius: 20 },
  snake: { name: '岛蛇', hp: 1, speed: 100, aggro: 130, damage: 9, radius: 11 },
  savage: { name: '野人', hp: 3, speed: 128, aggro: 300, damage: 11, radius: 15 },
  thrower: { name: '掷矛野人', hp: 2, speed: 96, aggro: 330, damage: 0, radius: 15 },
  elite: { name: '精英野人', hp: 8, speed: 104, aggro: 340, damage: 19, radius: 24, scale: 1.5 }
};
let projectiles = [];

function spawnEnemies(spawn) {
  enemies = [];
  const used = [];
  const pool = reachable.filter(r => {
    const t = map[r.y][r.x];
    if (t.solid || t.type === 'pond') return false;
    const px = (r.x + 0.5) * TILE, py = (r.y + 0.5) * TILE;
    const d = dist(px, py, spawn.x, spawn.y);
    if (d < 340 || d > 1250) return false;
    if (hill && dist(px, py, hill.x, hill.y) < 180) return false;
    if (wreck && dist(px, py, wreck.x, wreck.y) < 160) return false;
    return true;
  });
  const takeSpot = () => {
    for (let tries = 0; tries < 90; tries++) {
      if (!pool.length) return null;
      const r = pool[Math.floor(rand() * pool.length)];
      const px = (r.x + 0.5) * TILE, py = (r.y + 0.5) * TILE;
      if (!walkableAt(px, py)) continue;
      if (used.some(u => dist(px, py, u.x, u.y) < 95)) continue;
      used.push({ x: px, y: py });
      return { x: px, y: py };
    }
    return null;
  };
  const profile = ISLANDS[state.currentIsland] || ISLANDS[0];
  for (let i = 0; i < (profile.boars || 4); i++) {
    const s = takeSpot();
    if (s) addEnemy('boar', s.x, s.y);
  }
  for (let i = 0; i < (profile.snakes || 2); i++) {
    const s = takeSpot();
    if (s) addEnemy('snake', s.x, s.y);
  }
  // 旧营地与海蚀洞各有守卫，调查前要先清出空间
  storySites.forEach(site => {
    for (let i = 0; i < 12; i++) {
      const a = rand() * Math.PI * 2;
      const r = 92 + rand() * 34;
      const x = site.x + Math.cos(a) * r;
      const y = site.y + Math.sin(a) * r;
      if (!walkableAt(x, y)) continue;
      addEnemy(site.kind === 'camp' ? 'boar' : 'snake', x, y, true);
      break;
    }
  });
}

function addEnemy(type, x, y, guard = false) {
  const def = ENEMY_DEFS[type];
  // 雾林特色：野猪基础略快（冲锋机制见 updateEnemies，贴脸后有冷却窗口）
  if (enemies.length >= 70) return;
  const mistRage = type === 'boar' && (ISLANDS[state.currentIsland] || ISLANDS[0]).key === 'mist' ? 1.15 : 1;
  enemies.push({
    type, name: def.name, x, y, hp: def.hp, maxHp: def.hp,
    speed: def.speed * mistRage, aggro: def.aggro, damage: def.damage, radius: def.radius,
    scale: def.scale || 1, watchT: 0, throwCd: 1.2 + rand(), raid: false,
    dir: rand() * Math.PI * 2, phase: rand() * 6.28, wanderT: 0,
    attackCd: 0, stun: 0, hitFlash: 0, dead: false, guard
  });
}

function islandUnlocked(index) {
  if (index === 0) return true;
  if (index === 1) return state.story.blackbox;
  if (index === 2) return state.story.coil;
  if (index === 3) return state.story.battery;
  if (index === 4) return state.story.fuel;
  if (index === 5) return state.story.spark;
  return false;
}

function islandRequirement(index) {
  if (index === 1) return '需要黑匣子';
  if (index === 2) return '需要铜线圈';
  if (index === 3) return '需要蓄电池';
  if (index === 4) return '需要柴油';
  if (index === 5) return '需要点火模块';
  return '';
}

function saveCurrentIsland() {
  if (!map.length) return;
  islandCache.set(state.currentIsland, {
    map, reachable, nodes, fires, shelters, wreck, hill, beacon, dock,
    storySites, partSites, enemies, walls, traps,
    player: { x: state.player.x, y: state.player.y, dir: state.player.dir },
    camera: { x: camera.x, y: camera.y, tx: camera.tx, ty: camera.ty }
  });
}

function loadIsland(index) {
  const cached = islandCache.get(index);
  resetTouchInput(true);
  keys.clear();
  state.currentIsland = index;
  state.visited[index] = true;
  if (cached) {
    map = cached.map;
    reachable = cached.reachable;
    nodes = cached.nodes;
    fires = cached.fires;
    shelters = cached.shelters;
    wreck = cached.wreck;
    hill = cached.hill;
    beacon = cached.beacon;
    dock = cached.dock;
    storySites = cached.storySites;
    partSites = cached.partSites || [];
    enemies = cached.enemies;
    walls = cached.walls || [];
    traps = cached.traps || [];
    rocks = [];
    state.player.x = cached.player.x;
    state.player.y = cached.player.y;
    state.player.dir = cached.player.dir;
    camera.x = cached.camera.x;
    camera.y = cached.camera.y;
    camera.tx = cached.camera.tx;
    camera.ty = cached.camera.ty;
  } else {
    generateWorld(index);
  }
  state.phase = 'playing';
  refreshQuests();
  updateHUD();
  saveGame();
}

/* --------------------------- 输入与界面 --------------------------- */

let perfScale = 1;
function baseDPR() {
  const raw = window.devicePixelRatio || 1;
  const coarse = window.matchMedia && window.matchMedia('(pointer: coarse)').matches;
  const touch = (navigator.maxTouchPoints || 0) > 0;
  const cap = (coarse || touch) ? 1.5 : 2;
  return Math.max(0.7, Math.min(raw, cap) * perfScale);
}
function resize() {
  DPR = baseDPR();
  VW = window.innerWidth;
  VH = window.innerHeight;
  canvas.width = Math.floor(VW * DPR);
  canvas.height = Math.floor(VH * DPR);
  canvas.style.width = VW + 'px';
  canvas.style.height = VH + 'px';
  ctx.setTransform(DPR, 0, 0, DPR, 0, 0);
  nightCanvas.width = Math.floor(VW * DPR);
  nightCanvas.height = Math.floor(VH * DPR);
}
window.addEventListener('resize', () => {
  resize();
  if (interfaceMode === 'auto') applyInterfaceMode();
});
if (window.visualViewport) {
  window.visualViewport.addEventListener('resize', resize);
}

function prefersTouchLayout() {
  const coarse = window.matchMedia && window.matchMedia('(pointer: coarse)').matches;
  const noHover = window.matchMedia && window.matchMedia('(hover: none)').matches;
  const touch = (navigator.maxTouchPoints || 0) > 0;
  return (coarse && noHover) || (touch && window.innerWidth < 900) || window.innerWidth < 760;
}

function activeInterfaceMode() {
  if (interfaceMode === 'mobile') return 'mobile';
  if (interfaceMode === 'desktop') return 'desktop';
  return prefersTouchLayout() ? 'mobile' : 'desktop';
}

function resetTouchInput(stopSprint = false) {
  touchInput.x = 0;
  touchInput.y = 0;
  touchInput.active = false;
  if (stopSprint) {
    touchSprint = false;
    const sprintBtn = document.querySelector('[data-touch="sprint"]');
    if (sprintBtn) sprintBtn.classList.remove('active');
  }
  try { joystickReset(); } catch (e) { /* 忽略指针释放异常 */ }
}

function applyInterfaceMode() {
  const mode = activeInterfaceMode();
  const mobile = mode === 'mobile';
  document.body.classList.toggle('mode-mobile', mobile);
  document.body.classList.toggle('mode-desktop', !mobile);
  const labels = { auto: '自动', desktop: '桌面', mobile: '手机' };
  const btn = $('modeBtn');
  if (btn) {
    btn.textContent = labels[interfaceMode];
    btn.title = `界面模式：${labels[interfaceMode]}（当前为${mobile ? '手机布局' : '桌面布局'}）· 点击切换`;
    btn.setAttribute('aria-label', btn.title);
  }
  const startBtn = $('startModeBtn');
  if (startBtn) {
    startBtn.textContent = '界面：' + labels[interfaceMode];
    startBtn.title = `当前为${mobile ? '手机布局' : '桌面布局'}，点击切换`;
  }
  if (!mobile) {
    resetTouchInput(true);
    $('quest').classList.remove('mobile-open');
  }
}

function cycleInterfaceMode() {
  interfaceMode = MODE_ORDER[(MODE_ORDER.indexOf(interfaceMode) + 1) % MODE_ORDER.length];
  try { localStorage.setItem('island_mode', interfaceMode); } catch (e) { /* 忽略 */ }
  applyInterfaceMode();
  if (state.phase === 'playing') {
    const labels = { auto: '自动', desktop: '桌面', mobile: '手机' };
    log('界面：' + labels[interfaceMode], 'warn');
  }
}

function setupTouchControls() {
  const joy = $('joystick');
  const knob = $('joyKnob');
  if (!joy || !knob) return;

  const setFromEvent = e => {
    const r = joy.getBoundingClientRect();
    const cx = r.left + r.width / 2;
    const cy = r.top + r.height / 2;
    let dx = e.clientX - cx;
    let dy = e.clientY - cy;
    const maxR = r.width * 0.31;
    const len = Math.hypot(dx, dy);
    if (len > maxR) {
      dx = dx / len * maxR;
      dy = dy / len * maxR;
    }
    const strength = Math.min(1, len / maxR);
    if (strength < 0.14) {
      touchInput.x = 0;
      touchInput.y = 0;
      touchInput.active = false;
    } else {
      const n = Math.hypot(dx, dy) || 1;
      touchInput.x = dx / n * strength;
      touchInput.y = dy / n * strength;
      touchInput.active = true;
    }
    knob.style.transform = `translate(${dx}px, ${dy}px)`;
  };

  joystickReset = () => {
    if (joyPointerId !== null) {
      try { joy.releasePointerCapture(joyPointerId); } catch (e) { /* 已释放 */ }
      joyPointerId = null;
    }
    touchInput.x = 0;
    touchInput.y = 0;
    touchInput.active = false;
    knob.style.transform = 'translate(0, 0)';
    joy.classList.remove('active');
  };

  const canTouch = () => !uiModal && (state.phase === 'playing' || state.phase === 'sailing');

  joy.addEventListener('pointerdown', e => {
    if (!canTouch()) return;
    e.preventDefault();
    joyPointerId = e.pointerId;
    joy.classList.add('active');
    try { joy.setPointerCapture(e.pointerId); } catch (err) { /* 忽略 */ }
    setFromEvent(e);
  });
  joy.addEventListener('pointermove', e => {
    if (e.pointerId !== joyPointerId) return;
    e.preventDefault();
    setFromEvent(e);
  });
  const end = e => {
    if (joyPointerId === null || e.pointerId !== joyPointerId) return;
    joyPointerId = null;
    touchInput.x = 0;
    touchInput.y = 0;
    touchInput.active = false;
    knob.style.transform = 'translate(0, 0)';
    joy.classList.remove('active');
  };
  joy.addEventListener('pointerup', end);
  joy.addEventListener('pointercancel', end);
  joy.addEventListener('lostpointercapture', end);

  document.querySelectorAll('[data-touch]').forEach(btn => {
    btn.addEventListener('pointerdown', e => {
      if (!canTouch()) return;
      e.preventDefault();
      e.stopPropagation();
      const action = btn.dataset.touch;
      if (action === 'book') { openBook('notes'); }
      else if (action === 'interact') {
        if (state.phase === 'sailing') sailPokeShark();
        else interact();
      }
      else if (action === 'sprint') {
        touchSprint = !touchSprint;
        btn.classList.toggle('active', touchSprint);
      }
      else if (state.phase === 'playing' && action === 'rest') {
        toggleRest();
        btn.classList.toggle('active', state.resting);
      }
      if (window.navigator && typeof navigator.vibrate === 'function') {
        try { navigator.vibrate(8); } catch (err) { /* 忽略 */ }
      }
    });
  });
  $('touchUI').addEventListener('contextmenu', e => e.preventDefault());
}

function log(message, kind = '') {
  const box = $('log');
  const el = document.createElement('div');
  el.className = 'toast ' + kind;
  el.textContent = message;
  box.prepend(el);
  while (box.children.length > 4) box.lastChild.remove();
  setTimeout(() => {
    el.style.transition = 'opacity .5s';
    el.style.opacity = '0';
    setTimeout(() => el.remove(), 520);
  }, 5200);
}

function floatText(x, y, text, color) {
  capPush(state.floats, { x, y, text, color: color || '#f4e3b8', life: 1.3, max: 1.3 }, CAP_FLOAT);
}

// 受击血珠：5-8 个小红点向四周飞溅淡出
function spawnBlood(x, y) {
  const count = 5 + Math.floor(Math.random() * 4);
  for (let i = 0; i < count; i++) {
    const a = Math.random() * Math.PI * 2;
    const sp = 40 + Math.random() * 95;
    capPush(particles, {
      x, y: y - 6,
      vx: Math.cos(a) * sp,
      vy: Math.sin(a) * sp - 22,
      life: 0.5 + Math.random() * 0.35,
      max: 0.85,
      r: 1 + Math.random() * 1.4
    }, CAP_BLOOD);
  }
}

function updateParticles(dt) {
  for (const p of particles) {
    p.x += p.vx * dt;
    p.y += p.vy * dt;
    p.vy += 230 * dt;
    p.vx *= 0.94;
    p.life -= dt;
  }
  particles = particles.filter(p => p.life > 0);
}

function drawParticles() {
  if (!particles.length) return;
  ctx.save();
  particles.forEach(p => {
    const s = worldToScreen(p.x, p.y);
    ctx.globalAlpha = clamp(p.life / p.max, 0, 1);
    ctx.fillStyle = '#c8402f';
    ctx.beginPath(); ctx.arc(s.x, s.y, p.r, 0, Math.PI * 2); ctx.fill();
  });
  ctx.restore();
}

function addItem(id, n) {
  if (!ITEMS[id] || n <= 0) return;
  state.inv[id] = (state.inv[id] || 0) + n;
  if (id === 'wood') { state.totalWood += n; state.totalWoodGathered = (state.totalWoodGathered || 0) + n; }
  invDirty = true;
  const p = state.player;
  floatText(p.x, p.y - 32, '+' + n + ' ' + ITEMS[id].name);
}

function removeItem(id, n = 1) {
  if ((state.inv[id] || 0) < n) return false;
  state.inv[id] -= n;
  if (state.inv[id] <= 0) state.inv[id] = 0;
  invDirty = true;
  return true;
}

// 工具磨损：耐久归零即损坏，从工具包移除，需要重新制作。
function damageTool(id, amount) {
  const max = state.toolMaxDur[id] || 0;
  if (!max || !state.tools[id] || amount <= 0) return;
  // 兜底：拥有工具却没有耐久数据时（异常状态）按满耐久处理，避免出现"永不磨损"的工具
  if (!(state.toolDur[id] > 0)) state.toolDur[id] = max;

  const before = state.toolDur[id];
  const after = Math.max(0, before - amount);
  state.toolDur[id] = after;
  invDirty = true;

  if (after > 0 && after <= max * 0.2 && before > max * 0.2) {
    log('快坏了', 'warn');
  }
  if (after <= 0) {
    state.tools[id] = false;
    state.toolDur[id] = 0;
    log('工具坏了', 'bad');
    floatText(state.player.x, state.player.y - 32, '工具损坏！', '#e58a72');
    state.shake = Math.max(state.shake, 0.14);
  }
  renderToolBadges();
}

// HUD 上的工具徽章：耐久数字按 蓝 / 黄 / 红 三档着色（≤50% 黄，≤20% 红）
function renderToolBadges() {
  const box = $('tools');
  if (!box) return;
  let html = Object.keys(TOOL_NAMES).filter(k => state.tools[k]).map(k => {
    const dur = Math.ceil(state.toolDur[k]);
    const max = state.toolMaxDur[k];
    const pct = max ? dur / max : 0;
    const tone = pct <= 0.2 ? 'low' : (pct <= 0.5 ? 'warn' : 'ok');
    return `<span class="tool-badge" title="${TOOL_NAMES[k]} 耐久 ${dur}/${max}">${TOOL_NAMES[k]} <b class="dur ${tone}">${dur}</b></span>`;
  }).join('');
  if (state.tools.torch) html += '<span class="tool-badge" title="照亮货舱">火把</span>';
  box.innerHTML = html || '<span class="tool-badge" style="opacity:.45">暂无工具</span>';
}

function canPay(cost) {
  return Object.keys(cost).every(k => (state.inv[k] || 0) >= cost[k]);
}
function pay(cost) {
  Object.keys(cost).forEach(k => { state.inv[k] -= cost[k]; });
  invDirty = true;
}
function costText(cost) {
  return Object.keys(cost).map(k => {
    const ok = (state.inv[k] || 0) >= cost[k];
    return `<span class="${ok ? 'have' : 'lack'}">${ITEMS[k].name} ${state.inv[k] || 0}/${cost[k]}</span>`;
  }).join('');
}
function missingText(cost) {
  return Object.keys(cost).filter(k => (state.inv[k] || 0) < cost[k])
    .map(k => `${ITEMS[k].name}×${cost[k] - (state.inv[k] || 0)}`).join('、');
}

function renderInventory() {
  const box = $('inventory');
  const entries = Object.keys(ITEMS).filter(k => state.inv[k] > 0);
  let html = '';
  entries.forEach(id => {
    const it = ITEMS[id];
    html += `<button class="slot" data-item="${id}" title="${it.name}：${it.desc}">
      <span>${it.icon}</span><b class="n">${state.inv[id]}</b></button>`;
  });
  for (let i = entries.length; i < 8; i++) html += '<div class="slot empty">·</div>';
  box.innerHTML = html;
  invDirty = false;
  renderToolBadges();
}

function buildQuestList() { const el = $('questList'); if (el) el.innerHTML = ''; }

function refreshQuests() {
  if (state.phase !== 'playing') return;
  const key = (ISLANDS[state.currentIsland] || ISLANDS[0]).key;
  const total = STORY_DB[key].main.length;
  const read = nodesRead(key);
  const part = partOf(key);
  let text = '在岛上搜寻线索';
  const caveNodeUnread = !!(caveEntrance && caveEntrance.key === key && !state.storyNodes[caveEntrance.siteId]);
  if (caveNodeUnread && read > 0) text = '去冰洞深处看看';
  else if (read >= total && part) text = partUnlocked(part) ? '取回关键部件' : '回冰洞深处看看';
  else if (read > 0) text = '继续追踪线索';
  else if (key === 'signal') text = '去北面高地';
  $('questList').innerHTML = '<li class="active">' + text + '</li>';
  $('questCount').textContent = read + '/' + total;
  $('chapterText').textContent = '第 ' + state.day + ' 天 · 寻找失事真相';
  const loreLeft = STORY_DB[key].lore.filter(e => !state.lore[e.id]).length;
  const tab = document.querySelector('.book-tab[data-tab="notes"]');
  if (tab) tab.classList.toggle('has-new', loreLeft > 0);
}

function updateHUD() {
  const s = state.stats;
  ['health', 'hunger', 'thirst', 'energy', 'warmth'].forEach(k => {
    const v = Math.round(clamp(s[k], 0, 100));
    $('v-' + k).textContent = v;
    const cap = k === 'health' ? (state.maxHealth || 100) : 100;
    $('b-' + k).style.width = clamp(v / cap * 100, 0, 100) + '%';
  });
  const hh = Math.floor(state.clock / 60) % 24;
  const mm = Math.floor(state.clock % 60);
  $('dayText').textContent = '第 ' + state.day + ' 天';
  $('clockText').textContent = String(hh).padStart(2, '0') + ':' + String(mm).padStart(2, '0');
  const w = WEATHERS[state.weather];
  $('weatherIcon').textContent = w.icon;
  $('weatherText').textContent = w.name;
  $('phaseText').textContent = getPhaseName();

  let tags = '';
  if (state.sick) tags += '<span class="tag">肠胃炎</span>';
  if (state.poison > 0) tags += '<span class="tag cold">中毒</span>';
  if (state.suffocate) tags += '<span class="tag cold">窒息</span>';
  if (state.bleed > 0) tags += '<span class="tag cold">流血</span>';
  if (s.warmth < 35) tags += '<span class="tag cold">失温</span>';
  if (s.energy <= 0) tags += '<span class="tag cold">力竭</span>';
  if (enemies.some(e => !e.dead && dist(state.player.x, state.player.y, e.x, e.y) < e.aggro)) {
    tags += '<span class="tag cold">野兽逼近</span>';
  }
  $('statusTags').innerHTML = tags;
  const energyStat = document.querySelector('.stat[data-k="energy"]');
  if (energyStat) energyStat.classList.toggle('exhausted', s.energy <= 0);
  const debuffs = [];
  if (state.bleed > 0) debuffs.push({ icon: '🩸', name: '流血', time: Math.ceil(state.bleed), tip: '持续掉血 · 体力消耗×2 · 疾跑加剧 · 草药/睡眠可解' });
  if (state.poison > 0) debuffs.push({ icon: '☠️', name: '中毒', time: Math.ceil(state.poison), tip: '移速 -20% · 持续掉血 · 只能靠草药' });
  if (state.fracture) debuffs.push({ icon: '🦴', name: '骨折', time: 0, tip: '无法疾跑 · 移动额外耗体 · 需要夹板或睡眠' });
  if (s.warmth < 20) debuffs.push({ icon: '🥶', name: '失温', time: 0, tip: '攻击力减半 · 体力恢复极慢 · 靠近火源或喝热茶' });
  if (s.hunger <= 0) debuffs.push({ icon: '🍽️', name: '饥饿', time: 0, tip: '体力上限减半 · 眼前发黑 · 快吃东西' });
  if (s.thirst <= 0) debuffs.push({ icon: '💧', name: '脱水', time: 0, tip: '体力上限减半 · 眼前发黑 · 快喝水' });
  const bar = $('debuffBar');
  if (bar) bar.innerHTML = debuffs.map(d => '<span class="debuff" data-tip="' + d.tip + '"><b>' + d.icon + '</b><small>' + d.name + (d.time ? ' ' + d.time + 's' : '') + '</small></span>').join('');
  $('chapterText').textContent = storyChapter();

  let body = '状态良好';
  if (state.bleed > 0) body = '伤口在流血';
  else if (state.sick) body = '肠胃不适';
  else if (s.warmth < 30) body = '体温过低';
  else if (s.thirst < 20) body = '严重口渴';
  else if (s.hunger < 20) body = '饥肠辘辘';
  else if (s.energy < 20) body = '精疲力竭';
  $('bodyState').textContent = body;

  // 探索引导交给【手记】：不再显示常驻雷达/距离
  $('compass').classList.add('hidden');
  $('mobileCompass').classList.add('hidden');

  const restTouch = document.querySelector('[data-touch="rest"]');
  if (restTouch) restTouch.classList.toggle('active', state.resting);
  const sprintTouch = document.querySelector('[data-touch="sprint"]');
  if (sprintTouch) sprintTouch.classList.toggle('active', touchSprint);

  if (beacon) {
    $('finale').classList.remove('hidden');
    $('rescueTime').textContent = Math.max(0, Math.ceil(RESCUE_TIME - beacon.progress));
    $('fuelBar').style.width = clamp(beacon.fuel / 100 * 100, 0, 100) + '%';
    $('fuelText').textContent = beacon.fuel > 0
      ? `烽火燃料 ${Math.ceil(beacon.fuel)} 秒 · 靠近按 E 添柴`
      : '烽火即将熄灭！快回到高地添柴！';
    $('fuelText').style.color = beacon.fuel > 0 ? '#a68c6b' : '#e89b84';
  } else {
    $('finale').classList.add('hidden');
  }

  const c = getContext();
  const prompt = $('prompt');
  if (c) {
    const label = c.label;
    if (label !== currentPrompt) {
      $('promptText').textContent = label;
      currentPrompt = label;
    }
    prompt.classList.remove('hidden');
  } else {
    prompt.classList.add('hidden');
    currentPrompt = '';
  }

  if (invDirty) renderInventory();
  refreshQuests();
}

/* --------------------------- 时间与天气 --------------------------- */

function getPhaseName() {
  const h = state.clock / 60;
  if (h >= 5 && h < 8) return '清晨';
  if (h >= 8 && h < 17) return '白昼';
  if (h >= 17 && h < 19) return '黄昏';
  return '夜晚';
}
function isNight() {
  const h = state.clock / 60;
  return h >= 19 || h < 6;
}
function darkness() {
  const h = state.clock / 60;
  if (h >= 19 || h < 5) return 0.85;
  if (h >= 17) return (h - 17) / 2 * 0.85;
  if (h < 7) return (1 - (h - 5) / 2) * 0.85;
  return 0;
}
function changeWeather() {
  const roll = Math.random();
  let next = 'clear';
  if (roll < 0.12) next = 'storm';
  else if (roll < 0.35) next = 'rain';
  else if (roll < 0.62) next = 'cloudy';
  state.weather = next;
  state.weatherTimer = 70 + Math.random() * 80;
  if (next === 'rain') log('下雨了', 'warn');
  else if (next === 'storm') log('风暴来了', 'bad');
  else if (next === 'cloudy') log('天阴了');
  else log('放晴了', 'good');
}

/* --------------------------- 交互 --------------------------- */

function nearestNode(maxDist = 56) {
  let best = null, bd = maxDist;
  for (const n of nodes) {
    if (n.uses <= 0) continue;
    if (n.type === 'driftwood' && n.uses <= 0) continue;
    const d = dist(state.player.x, state.player.y, n.x, n.y);
    if (d < bd) { bd = d; best = n; }
  }
  return best;
}
function nearestFire(maxDist = 82) {
  let best = null, bd = maxDist;
  for (const f of fires) {
    const d = dist(state.player.x, state.player.y, f.x, f.y);
    if (d < bd) { bd = d; best = f; }
  }
  return best;
}
function litFireNear(maxDist = 132) {
  return fires.some(f => f.fuel > 0 && dist(state.player.x, state.player.y, f.x, f.y) < maxDist)
    || (beacon && beacon.fuel > 0 && dist(state.player.x, state.player.y, beacon.x, beacon.y) < 150);
}
function nearestShelter(maxDist = 80) {
  let best = null, bd = maxDist;
  for (const s of shelters) {
    const d = dist(state.player.x, state.player.y, s.x, s.y);
    if (d < bd) { bd = d; best = s; }
  }
  return best;
}
function nearHill(maxDist = 112) {
  return !!hill && dist(state.player.x, state.player.y, hill.x, hill.y) < maxDist;
}
function nearBeacon(maxDist = 105) {
  return !!beacon && dist(state.player.x, state.player.y, beacon.x, beacon.y) < maxDist;
}
function nearPond(maxDist = 76) {
  const ptx = Math.floor(state.player.x / TILE);
  const pty = Math.floor(state.player.y / TILE);
  for (let y = pty - 2; y <= pty + 2; y++) for (let x = ptx - 2; x <= ptx + 2; x++) {
    if (!map[y] || !map[y][x] || map[y][x].type !== 'pond') continue;
    const cx = (x + 0.5) * TILE, cy = (y + 0.5) * TILE;
    if (dist(state.player.x, state.player.y, cx, cy) < maxDist) return true;
  }
  return false;
}
function nearWater(maxDist = 80) {
  const fx = state.player.x + Math.cos(state.player.dir) * 42;
  const fy = state.player.y + Math.sin(state.player.dir) * 42;
  for (let y = 0; y < MAP_H; y++) {
    // only examine tiles within two tiles of the facing point
    const ty = Math.floor(fy / TILE), tx = Math.floor(fx / TILE);
    if (Math.abs(y - ty) > 2) continue;
    for (let x = Math.max(0, tx - 2); x <= Math.min(MAP_W - 1, tx + 2); x++) {
      const t = map[y][x];
      if (t.type !== 'shallow' && t.type !== 'deep') continue;
      if (dist(fx, fy, (x + 0.5) * TILE, (y + 0.5) * TILE) < maxDist) return true;
    }
  }
  return false;
}

function nearestEnemy(maxDist = 68) {
  let best = null, bd = maxDist;
  for (const e of enemies) {
    if (e.dead) continue;
    const d = dist(state.player.x, state.player.y, e.x, e.y);
    if (d < bd) { bd = d; best = e; }
  }
  return best;
}

function attackEnemy(e) {
  if (!e || e.dead || state.phase !== 'playing') return;
  if (state.attackCd > 0) return;
  const p = state.player;
  const spear = !!state.tools.spear;
  const exhausted = state.stats.energy <= 0;
  if (exhausted && Math.random() < 0.5) {
    state.attackCd = 0.45;
    p.dir = Math.atan2(e.y - p.y, e.x - p.x);
    floatText(e.x, e.y - 24, 'MISS（脱力）', '#c9b18a');
    log('脱力，打空了', 'bad');
    return;
  }
  let damage = state.stats.warmth < 20 ? Math.max(1, Math.round((spear ? 2 : 1) * 0.5)) : (spear ? 2 : 1);
  if (exhausted) damage = Math.max(1, Math.round(damage * 0.5));
  state.attackCd = 0.45;
  state.stats.energy = clamp(state.stats.energy - 1.5, 0, 100);
  p.dir = Math.atan2(e.y - p.y, e.x - p.x);
  e.hp -= damage;
  e.hitFlash = 0.28;
  e.stun = 0.55;
  state.shake = Math.max(state.shake, 0.1);
  e.attackCd = Math.max(e.attackCd, 0.8);
  const a = Math.atan2(e.y - p.y, e.x - p.x);
  const nx = e.x + Math.cos(a) * 18;
  const ny = e.y + Math.sin(a) * 18;
  if (walkableAt(nx, e.y)) e.x = nx;
  if (walkableAt(e.x, ny)) e.y = ny;
  floatText(e.x, e.y - 24, spear ? '-2' : '-1', '#f0c078');
  if (spear) damageTool('spear', TOOL_WEAR.attack);
  if (e.hp <= 0) {
    e.dead = true;
    state.kills++;
    unlockAchievement('first_blood', '首次击杀野兽');
    if (e.type === 'boar') {
      addItem('meat', 2);
      log('野猪倒下', 'good');
    } else {
      addItem('herb', 1);
      log('蛇死了', 'good');
    }
    refreshQuests();
    return;
  }
  if (spear) {
    log('长矛命中', 'warn');
  } else {
    log('需要长矛', 'bad');
    hurtPlayer(4, e.name);
  }
}

function hurtPlayer(amount, source) {
  if (state.phase !== 'playing' || state.invuln > 0) return;
  state.invuln = 0.9;
  state.hurt = 0.95;
  state.shake = Math.max(state.shake, 0.6);
  state.stats.health = clamp(state.stats.health - amount, 0, state.maxHealth);
  spawnBlood(state.player.x, state.player.y);
  floatText(state.player.x, state.player.y - 34, `-${amount} 生命`, '#e58a72');
  Sfx.hurt();
  log('受伤了', 'bad');
  if (amount >= 10) {
    state.bleed = Math.max(state.bleed, 5);
    log('流血了', 'bad');
  }
  if (source === '岛蛇') {
    state.poison = Math.max(state.poison, 5);
    log('中毒了！', 'bad');
  }
  if ((source === '野猪' || source === '落石') && !state.fracture
      && state.day > 2 && state.gameTime >= (state.fractureImmuneUntil || 0)
      && Math.random() < 0.6) {
    state.fracture = true;
    log('骨头断了', 'bad');
  }
  if (state.stats.health <= 0) endGame(false);
}

function wallNear(x, y, pad) {
  for (const w of walls) {
    if (Math.hypot(w.x - x, w.y - y) < 24 + (pad || 0)) return w;
  }
  return null;
}

function moveEnemy(e, dt, speed) {
  const step = speed * dt;
  const nx = e.x + Math.cos(e.dir) * step;
  const ny = e.y + Math.sin(e.dir) * step;
  let moved = false;
  if (walkableAt(nx, e.y) && !wallNear(nx, e.y, e.radius * 0.25)) { e.x = nx; moved = true; }
  if (walkableAt(e.x, ny) && !wallNear(e.x, ny, e.radius * 0.25)) { e.y = ny; moved = true; }
  if (!moved) {
    e.dir += Math.PI * (0.5 + rand() * 0.5);
    e.wanderT = 0.8;
  }
}

function updateProjectiles(dt) {
  for (const pr of projectiles) {
    pr.x += pr.vx * dt;
    pr.y += pr.vy * dt;
    pr.life -= dt;
    if (!pr.hit && dist(pr.x, pr.y, state.player.x, state.player.y) < 20) {
      pr.hit = true;
      hurtPlayer(7, '石矛');
    }
  }
  projectiles = projectiles.filter(pr => pr.life > 0 && !pr.hit);
}

function spawnRaid() {
  const n = 3 + Math.floor(rand() * 3);
  const kinds = [];
  for (let i = 0; i < n; i++) kinds.push(i < 2 ? 'thrower' : 'savage');
  if (state.day >= 4) kinds.push('elite');
  const spawned = spawnAround(kinds, state.player, 430);
  if (spawned) {
    Sfx.savageCry();
    log('夜袭！', 'bad');
  }
}

function updateEnemies(dt) {
  const p = state.player;
  const night = isNight();
  for (const e of enemies) {
    if (e.dead) continue;
    e.hitFlash = Math.max(0, e.hitFlash - dt);
    e.stun = Math.max(0, e.stun - dt);
    e.attackCd = Math.max(0, e.attackCd - dt);
    e.sprintCd = Math.max(0, (e.sprintCd || 0) - dt);

    // 尖刺陷阱：踩中扣 3 血 + 眩晕 2 秒
    const trap = traps.find(t => Math.hypot(t.x - e.x, t.y - e.y) < 18);
    if (trap) {
      traps = traps.filter(t => t !== trap);
      e.hp -= 3;
      e.stun = 2;
      e.hitFlash = 0.3;
      Sfx.chop();
      log('陷阱命中', 'good');
      if (e.hp <= 0) { e.dead = true; continue; }
    }

    // 野人夜袭时优先拆栅栏
    if (night && (e.type === 'savage' || e.type === 'elite')) {
      const wall = wallNear(e.x, e.y, 50);
      if (wall) {
        e.dir = Math.atan2(wall.y - e.y, wall.x - e.x);
        e.wallCd = Math.max(0, (e.wallCd || 0) - dt);
        if (e.wallCd <= 0) {
          e.wallCd = 1;
          wall.hp -= e.type === 'elite' ? 3 : 1;
          if (wall.hp <= 0) {
            walls = walls.filter(w => w !== wall);
            log('栅栏被打烂', 'bad');
            Sfx.chop();
          } else {
            state.shake = Math.max(state.shake, 0.12);
          }
        }
        continue;
      }
    }

    const d = dist(p.x, p.y, e.x, e.y);
    if (d > 1200) {
      e.wanderT -= dt;
      if (e.wanderT <= 0) { e.dir = rand() * Math.PI * 2; e.wanderT = 2 + rand() * 3; }
      continue;
    }
    const novice = state.currentIsland === 0 && state.day <= 2 ? 0.5 : 1;
    const aggroRange = e.aggro * (night ? 1.5 : 1) * novice;

    // 掷矛野人：保持 150 距离，投掷石矛
    if (e.type === 'thrower') {
      e.throwCd = Math.max(0, (e.throwCd || 0) - dt);
      e.dir = Math.atan2(p.y - e.y, p.x - e.x);
      if (d < 130) moveEnemy(e, dt, e.speed);
      else if (d > 175) moveEnemy(e, dt, e.speed);
      if (e.throwCd <= 0 && d < 340) {
        e.throwCd = 2.4;
        const a = Math.atan2(p.y - e.y, p.x - e.x);
        if (projectiles.length < 40) projectiles.push({ x: e.x, y: e.y, vx: Math.cos(a) * 330, vy: Math.sin(a) * 330, life: 1.7 });
        Sfx.chop();
      }
      continue;
    }

    // 白天：野人盯着玩家看几秒，然后逃跑（心理压力）
    if ((e.type === 'savage' || e.type === 'elite') && !night && !e.raid) {
      if (d < e.aggro) {
        if (e.watchT <= 0) {
          e.watchT = 2.4 + rand() * 1.6;
          if (rand() < 0.5) Sfx.savageCry();
        }
        e.watchT -= dt;
        if (e.watchT > 0) {
          e.dir = Math.atan2(p.y - e.y, p.x - e.x);
        } else {
          e.dir = Math.atan2(e.y - p.y, e.x - p.x);
          moveEnemy(e, dt, e.speed * 1.2);
        }
      } else {
        e.wanderT -= dt;
        if (e.wanderT <= 0) { e.dir = rand() * Math.PI * 2; e.wanderT = 1.5 + rand() * 2; }
        moveEnemy(e, dt, e.speed * 0.35);
      }
      continue;
    }

    if (e.stun <= 0 && d < aggroRange) {
      e.dir = Math.atan2(p.y - e.y, p.x - e.x);
      // 野猪冲锋：只在拉开距离时加速；贴脸攻击后进入冷却，给玩家逃跑/反击窗口
      const sprint = e.type === 'boar' && e.sprintCd <= 0 && d > 130;
      moveEnemy(e, dt, e.speed * (night ? 1.18 : 1) * (sprint ? 1.5 : 1));
      if (d < e.radius + 20 && e.attackCd <= 0) {
        e.attackCd = e.type === 'boar' ? 1.35 : 1.7;
        e.sprintCd = e.type === 'boar' ? 2.4 : 1;
        hurtPlayer(e.damage, e.name);
        const a = Math.atan2(p.y - e.y, p.x - e.x);
        const nx = p.x + Math.cos(a) * 28;
        const ny = p.y + Math.sin(a) * 28;
        if (walkableAt(nx, p.y)) p.x = nx;
        if (walkableAt(p.x, ny)) p.y = ny;
      }
    } else {
      e.wanderT -= dt;
      if (e.wanderT <= 0) {
        e.dir = rand() * Math.PI * 2;
        e.wanderT = 1.4 + rand() * 2.2;
      }
      moveEnemy(e, dt, 18);
    }
  }
  enemies = enemies.filter(e => !e.dead);
}

function getContext() {
  if (state.phase !== 'playing' || uiModal) return null;
  const p = state.player;
  const enemy = nearestEnemy(66);
  if (state.escapeMode && boat && dist(p.x, p.y, boat.x, boat.y) < 62) {
    return { type: 'boat', label: '登上救援小艇' };
  }
  if (enemy) {
    return {
      type: 'enemy', enemy,
      label: (state.tools.spear ? '用长矛攻击 ' : '用木棍攻击 ') + enemy.name + (state.tools.spear ? '' : '（危险）')
    };
  }
  if (inCave) {
    if (dist(p.x, p.y, caveBack.x, caveBack.y) < 70) return { type: 'caveExit', label: '离开冰洞' };
  } else if (caveEntrance && dist(p.x, p.y, caveEntrance.x, caveEntrance.y) < 70) {
    return { type: 'cave', label: '按 E 进入地下冰洞（极寒）' };
  }
  const loreNear = nearestLore(62);
  if (loreNear) return { type: 'lore', site: loreNear, label: '阅读档案 · ' + loreNear.title };
  const partNear = partSites.find(pp => !pp.taken && dist(p.x, p.y, pp.x, pp.y) < 62);
  if (partNear) {
    if (!partUnlocked(partNear)) return { type: 'partLocked', part: partNear, label: '这里空无一物' };
    return { type: 'part', part: partNear, label: '取回 ' + ITEMS[partNear.item].name };
  }
  const site = nearestStorySite();
  if (site) {
    return { type: 'story', site, label: (site.found ? '重读线索 · ' : '调查 · ') + site.name };
  }
  if (wreck && !wreck.looted && dist(p.x, p.y, wreck.x, wreck.y) < 68) {
    return { type: 'wreck', label: '搜索飞机残骸' };
  }
  if (dock && dist(p.x, p.y, dock.x, dock.y) < 72) {
    if (beacon) return { type: 'dock', label: '烽火燃烧中 · 不能离岛' };
    if (!state.story.raftFixed) return { type: 'raft', label: '修补木筏（木材10 纤维5 帆布1）' };
    return { type: 'dock', label: '打开航海图' };
  }
  if (beacon && nearBeacon()) {
    return { type: 'beacon', label: beacon.fuel > 0 ? '为烽火添柴（+25 秒）' : '重新点燃烽火（+25 秒）' };
  }
  if (!beacon && nearHill()) {
    const cost = RECIPES.find(r => r.id === 'beacon').cost;
    return { type: 'hill', label: canPay(cost) ? '在信号高地建造烽火台' : '查看烽火台材料（还缺材料）' };
  }
  const n = nearestNode();
  if (n) {
    const def = NODE_DEFS[n.type];
    return { type: 'node', node: n, label: `${def.verb} ${def.name}` };
  }
  const f = nearestFire();
  if (f) return { type: 'fire', fire: f, label: f.fuel > 0 ? '添一根木柴（+30 秒）' : '重新点燃篝火（消耗木材）' };
  const sh = nearestShelter();
  if (sh) return { type: 'shelter', shelter: sh, label: isNight() ? '在庇护所睡到清晨' : '庇护所 · 夜晚可以入睡' };
  if (nearPond()) {
    return { type: 'pond', label: state.tools.waterskin && state.inv.water < 3 ? '用水囊取一份生水' : '饮用池塘生水（可能致病）' };
  }
  if (nearWater()) {
    return { type: 'fish', label: state.tools.spear ? '用长矛捕鱼' : '需要一根长矛才能捕鱼' };
  }
  return null;
}

function interact() {
  const c = getContext();
  if (!c) return;
  if (c.type === 'enemy') attackEnemy(c.enemy);
  else if (c.type === 'cave') {
    if (!state.tools.torch) log('里面太黑了，你需要火把才能进洞。', 'warn');
    else enterCave();
  }
  else if (c.type === 'caveExit') leaveCave();
  else if (c.type === 'lore') collectLore(c.site);
  else if (c.type === 'part') collectPart(c.part);
  else if (c.type === 'partLocked') log('这里空无一物，也许手记里有其他线索。', 'warn');
  else if (c.type === 'story') inspectStorySite(c.site);
  else if (c.type === 'wreck') lootWreck();
  else if (c.type === 'raft') repairRaft();
  else if (c.type === 'boat') winGame();
  else if (c.type === 'dock') openMap();
  else if (c.type === 'hill') tryBuildBeacon();
  else if (c.type === 'beacon') addBeaconFuel();
  else if (c.type === 'node') gatherNode(c.node);
  else if (c.type === 'fire') addFireFuel(c.fire);
  else if (c.type === 'shelter') trySleep(c.shelter);
  else if (c.type === 'pond') drinkPond();
  else if (c.type === 'fish') fish();
}

function gatherNode(n) {
  if (n.uses <= 0) return;
  if (state.stats.energy <= 0) {
    log('你连举起工具的力气都没有了。', 'bad');
    return;
  }
  const p = state.player;
  p.dir = Math.atan2(n.y - p.y, n.x - p.x);
  // 先记住这一下有没有用斧头：奖励按本次挥砍结算，磨损放到结算之后再扣，
  // 避免"斧头正好在这一次砍断"导致这次拿不到加成。
  const axeSwing = !!state.tools.axe && (n.type === 'palm' || n.type === 'tree');
  let energy = NODE_DEFS[n.type].energy;
  if (axeSwing) energy -= 2;
  state.stats.energy = clamp(state.stats.energy - energy, 0, 100);
  n.uses--;
  if (n.type === 'palm') {
    const amount = axeSwing ? 3 : 2;
    addItem('wood', amount);
    if (Math.random() < 0.38) addItem('coconut', 1);
    log('木材+' + amount);
  } else if (n.type === 'tree') {
    const amount = axeSwing ? 4 : 3;
    addItem('wood', amount);
    addItem('fiber', 1);
    log('木材+' + amount);
  } else if (n.type === 'bush') {
    addItem('berries', 2);
    addItem('fiber', 1);
    log('浆果+2');
  } else if (n.type === 'rock') {
    addItem('stone', state.tools.axe ? 2 : 2);
    log('石块+2');
  } else if (n.type === 'driftwood') {
    addItem('wood', 3);
    addItem('fiber', 1);
    log('木材+3');
  } else if (n.type === 'herb') {
    addItem('herb', 1);
    log('草药+1');
  }
  if (axeSwing) { damageTool('axe', TOOL_WEAR.chop); }
  if (n.type === 'palm' || n.type === 'tree' || n.type === 'rock') Sfx.chop();
  if (n.uses <= 0) {
    if (NODE_DEFS[n.type].regrow > 0) n.regrowAt = state.gameTime + NODE_DEFS[n.type].regrow;
    else n.dead = true;
  }
}

function lootWreck() {
  if (!wreck || wreck.looted) return;
  wreck.looted = true;
  addItem('wood', 2);
  addItem('fiber', 3);
  addItem('berries', 2);
  addItem('herb', 1);
  addItem('canvas', 1);
  Sfx.playItem();
  state.stats.health = clamp(state.stats.health + 6, 0, state.maxHealth);
  log('拿到帆布和黑匣子', 'good');
  refreshQuests();
  showStory('CHAPTER I · 飞机残骸', '黑匣子还在响', [
    '你撬开变形的驾驶舱隔板，在断裂的仪表台下面摸到一只冰冷的金属盒。外壳被海水泡得发白，指示灯却还在极慢地闪。',
    '黑匣子的电池快耗尽了。你把耳朵贴上去，只听见最后一段录音：',
    '<span class="story-quote">“……这里是海燕 704。货舱起火，准备迫降。北面有高地，旧气象站的中继器也许还能用。把线圈接上……重复，北面高地……”</span>',
    '录音在这里断了。你想起出发前货舱清单上的字样：<b>气象站补给 · 备用无线电组件</b>。这不是一架普通的航班。',
    '<span class="story-note">线索更新：黑匣子 · 旧气象站中继器</span>'
  ], () => {
    log('去南岸木筏', 'good');
  });
}

function addFireFuel(f) {
  if ((state.inv.wood || 0) < 1) { log('没柴了', 'bad'); return; }
  removeItem('wood', 1);
  f.fuel = Math.min(120, f.fuel + 30);
  log('篝火+30秒', 'good');
}
function addBeaconFuel() {
  if (!beacon) return;
  if ((state.inv.wood || 0) < 1) { log('烽火缺柴', 'bad'); return; }
  removeItem('wood', 1);
  beacon.fuel = Math.min(100, beacon.fuel + 25);
  beacon.emptyWarned = false;
  log('烽火+25秒', 'good');
}

function openConfirm(text, onYes) {
  if (state.phase !== 'playing' || uiModal) return;
  uiModal = 'confirm';
  $('confirmText').textContent = text;
  confirmYesCallback = onYes;
  $('confirmModal').classList.remove('hidden');
}

function closeConfirm() {
  uiModal = null;
  $('confirmModal').classList.add('hidden');
  confirmYesCallback = null;
}

function napSleep() {
  closeConfirm();
  state.clock = (state.clock + 180) % 1440;
  if (state.clock < 180) state.day++;
  state.stats.energy = 100;
  state.stats.hunger = clamp(state.stats.hunger - 15, 0, 100);
  state.stats.thirst = clamp(state.stats.thirst - 20, 0, 100);
  state.resting = false;
  state.bleed = 0;
  if (state.fracture) state.fractureImmuneUntil = state.gameTime + 90;
  state.fracture = false;
  log('体力回满', 'good');
}

let confirmYesCallback = null;

function trySleep() {
  if (!isNight()) {
    openConfirm('要在这里睡一觉吗？（消耗 3 小时，回满体力，但会增加饥饿与口渴）', napSleep);
    return;
  }
  if (state.stats.hunger < 12 || state.stats.thirst < 12) { log('太虚弱', 'bad'); return; }
  const beforeDay = state.day;
  if (state.clock >= 19 * 60) state.day++;
  state.clock = 6 * 60;
  state.stats.energy = 100;
  state.stats.health = clamp(state.stats.health + 10, 0, state.maxHealth);
  state.stats.hunger = clamp(state.stats.hunger - 18, 0, 100);
  state.stats.thirst = clamp(state.stats.thirst - 23, 0, 100);
  state.stats.warmth = clamp(state.stats.warmth + 26, 0, 100);
  state.resting = false;
  state.bleed = 0;
  if (state.fracture) state.fractureImmuneUntil = state.gameTime + 90;
  state.fracture = false;
  log('睡到清晨', 'good');
}

function drinkPond() {
  if (state.tools.waterskin && state.inv.water < 3) {
    addItem('water', 1);
    log('生水+1');
    damageTool('waterskin', TOOL_WEAR.fill);
    return;
  }
  state.stats.thirst = clamp(state.stats.thirst + 27, 0, 100);
  floatText(state.player.x, state.player.y - 30, '+27 口渴', '#8dd5e4');
  if (Math.random() < 0.38) {
    state.sick = true;
    log('肠胃炎！', 'bad');
  } else {
    log('口渴-27');
  }
}

function fish() {
  if (!state.tools.spear) { log('需要长矛', 'warn'); return; }
  if (state.weather === 'storm') { log('风浪太大', 'bad'); return; }
  if (state.fishCd > 0) return;
  state.fishCd = 1.8;
  state.stats.energy = clamp(state.stats.energy - 6, 0, 100);
  state.player.dir = Math.atan2(0, 1);
  if (Math.random() < 0.72) {
    addItem('fish', 1);
    state.totalFishCaught = (state.totalFishCaught || 0) + 1;
    log('鱼+1', 'good');
    damageTool('spear', TOOL_WEAR.fish);
  } else {
    log('鱼跑了', 'warn');
  }
}

function useItem(id) {
  if (state.phase !== 'playing' || uiModal) return;
  if (!state.inv[id]) return;
  const nearFire = litFireNear();

  if (id === 'blackbox' || id === 'coil' || id === 'battery' || id === 'fuel' || id === 'spark') {
    log(ITEMS[id].desc + ' 把它带到北部信号高地。');
    return;
  }
  if (id === 'meat' && nearFire) {
    removeItem('meat', 1); addItem('cookedMeat', 1);
    log('烤肉+1', 'good');
    return;
  }
  if (id === 'meat') {
    removeItem('meat', 1);
    state.stats.hunger = clamp(state.stats.hunger + 20, 0, 100);
    floatText(state.player.x, state.player.y - 30, '+20 饥饿', '#e0ad72');
    if (Math.random() < 0.4) {
      state.sick = true;
      log('生肉，恶心', 'bad');
    } else {
      log('饥饿+20');
    }
    return;
  }
  if (id === 'fish' && nearFire) {
    removeItem('fish', 1); addItem('cookedFish', 1);
    log('烤鱼+1', 'good');
    return;
  }
  if (id === 'water' && nearFire) {
    removeItem('water', 1); addItem('cleanWater', 1);
    log('净水+1', 'good');
    return;
  }
  if (id === 'fish') {
    removeItem('fish', 1);
    state.stats.hunger = clamp(state.stats.hunger + 18, 0, 100);
    floatText(state.player.x, state.player.y - 30, '+18 饥饿', '#e0ad72');
    if (Math.random() < 0.45) {
      state.sick = true;
      log('生鱼，恶心', 'bad');
    } else {
      log('饥饿+18');
    }
    return;
  }
  if (id === 'coconut' || id === 'berries' || id === 'cookedFish' || id === 'cookedMeat' || id === 'water' || id === 'cleanWater') {
    const f = FOOD[id];
    removeItem(id, 1);
    state.stats.hunger = clamp(state.stats.hunger + (f.hunger || 0), 0, 100);
    state.stats.thirst = clamp(state.stats.thirst + (f.thirst || 0), 0, 100);
    if (id === 'cookedFish') { state.stats.health = clamp(state.stats.health + 5, 0, state.maxHealth); state.stats.energy = clamp(state.stats.energy + 15, 0, 100); }
    if (id === 'cookedMeat') { state.stats.health = clamp(state.stats.health + 8, 0, state.maxHealth); state.stats.energy = clamp(state.stats.energy + 25, 0, 100); }
    if (id === 'coconut' || id === 'berries') state.stats.energy = clamp(state.stats.energy + 5, 0, 100);
    floatText(state.player.x, state.player.y - 30,
      [f.hunger ? '+' + f.hunger + ' 饥饿' : '', f.thirst ? '+' + f.thirst + ' 口渴' : ''].filter(Boolean).join('  '),
      id === 'cookedFish' ? '#e8c27d' : '#9ad7d9');
    if (id === 'water' && Math.random() < 0.35) {
      state.sick = true;
      log('生水，恶心', 'bad');
    } else {
      log('吃：' + ITEMS[id].name);
    }
    return;
  }
  if (id === 'tea') {
    removeItem('tea', 1);
    state.stats.energy = clamp(state.stats.energy + 40, 0, 100);
    state.buffSpeed = 15;
    state.stats.warmth = clamp(state.stats.warmth + 30, 0, 100);
    floatText(state.player.x, state.player.y - 30, '+40 体力', '#c9e6bd');
    log('体力+40', 'good');
    return;
  }
  if (id === 'splint') {
    removeItem('splint', 1);
    if (state.fracture) state.fractureImmuneUntil = state.gameTime + 90;
    state.fracture = false;
    log('骨头接上了', 'good');
    return;
  }
  if (id === 'herb') {
    removeItem('herb', 1);
    const hadBleed = state.bleed > 0;
    const hadPoison = state.poison > 0;
    state.bleed = 0;
    state.poison = 0;
    state.stats.health = clamp(state.stats.health + 5, 0, state.maxHealth);
    if (state.sick) {
      state.sick = false;
      log('草药解毒', 'good');
    } else if (hadPoison) {
      log('毒性压下去了', 'good');
    } else if (hadBleed) {
      log('血止住了', 'good');
    } else {
      log('草药下肚');
    }
    return;
  }
  log(ITEMS[id].name + '：' + ITEMS[id].desc);
}

/* --------------------------- 制作与建造 --------------------------- */

const BOOK_TABS = ['craft', 'notes', 'map', 'help'];
let bookTab = 'notes';
let bookSelected = null;

function openBook(tab) {
  if (state.phase !== 'playing' && state.phase !== 'menu') return;
  resetTouchInput();
  $('quest').classList.remove('mobile-open');
  uiModal = 'book';
  bookTab = BOOK_TABS.includes(tab) ? tab : 'notes';
  $('survivalBookModal').classList.remove('hidden');
  const tui = $('touchUI');
  if (tui) tui.style.display = 'none';
  switchBookTab(bookTab);
}

function switchBookTab(tab) {
  if (!BOOK_TABS.includes(tab)) return;
  bookTab = tab;
  document.querySelectorAll('.book-tab').forEach(b => b.classList.toggle('active', b.dataset.tab === tab));
  BOOK_TABS.forEach(t => {
    const panel = $('bookPanel' + t.charAt(0).toUpperCase() + t.slice(1));
    if (panel) panel.classList.toggle('hidden', t !== tab);
  });
  if (tab === 'craft') renderCraft();
  else if (tab === 'map') renderMap();
  else if (tab === 'notes') renderNotes();
}

function closeBook() {
  uiModal = null;
  $('survivalBookModal').classList.add('hidden');
  const tui = $('touchUI');
  if (tui) tui.style.display = '';
}

function openCraft() { openBook('craft'); }
function openHelp() { openBook('help'); }
function openMap() { openBook('map'); }
function closeCraft() { closeBook(); }
function closeHelp() { closeBook(); }
function closeMap() { closeBook(); }

function loreCollected(id) { return !!(state.lore && state.lore[id]) || !!(state.storyNodes && state.storyNodes[id]); }

function renderNotes() {
  const list = $('notesList');
  if (!list) return;
  let html = '';
  STORY_ORDER.forEach(key => {
    const isl = STORY_DB[key];
    const rows = [];
    isl.main.forEach(e => rows.push({ e, kind: '主线' }));
    isl.lore.forEach(e => rows.push({ e, kind: '档案' }));
    const gotCount = rows.filter(r => loreCollected(r.e.id)).length;
    html += '<div class="notes-group"><h4>' + isl.name + '<em>' + gotCount + '/' + rows.length + '</em></h4>';
    rows.forEach(({ e, kind }) => {
      const got = loreCollected(e.id);
      html += '<button class="notes-item' + (got ? '' : ' locked') + '" data-lore="' + e.id + '" aria-disabled="' + (got ? 'false' : 'true') + '">'
        + '<span class="notes-dot' + (got ? '' : ' silhouette') + '">' + (got ? '◆' : '?') + '</span>'
        + '<span class="notes-label">' + (got ? e.title : '？？？') + '</span><small>' + kind + '</small></button>';
    });
    html += '</div>';
  });
  list.innerHTML = html;
  if (!bookSelected || !loreCollected(bookSelected)) {
    let first = null;
    STORY_ORDER.some(k => {
      const all = STORY_DB[k].main.concat(STORY_DB[k].lore);
      const got = all.find(e => loreCollected(e.id));
      if (got) { first = got; return true; }
      return false;
    });
    bookSelected = first ? first.id : null;
  }
  renderNoteDetail();
  list.querySelectorAll('[data-lore]').forEach(btn => {
    btn.addEventListener('click', () => {
      bookSelected = btn.dataset.lore;
      renderNoteDetail();
    });
  });
}

function renderNoteDetail() {
  const box = $('notesDetail');
  if (!box) return;
  const e = bookSelected ? LORE_INDEX[bookSelected] : null;
  if (!e) {
    box.innerHTML = '<div class="notes-empty">还没有收集到任何档案。<br>在岛上留意发光的纸页与残留物。</div>';
    return;
  }
  const key = STORY_ORDER.find(k => STORY_DB[k].main.some(x => x.id === e.id) || STORY_DB[k].lore.some(x => x.id === e.id));
  const islName = STORY_DB[key] ? STORY_DB[key].name : '档案';
  if (!loreCollected(e.id)) {
    box.innerHTML = '<div class="notes-kicker">' + islName + ' · 未发现</div>'
      + '<h4 class="notes-unknown">？？？</h4>'
      + '<p class="notes-hint">这份记录还没有被找到。继续在' + islName + '搜索发光的纸页与残留物。</p>';
    return;
  }
  box.innerHTML = '<div class="notes-kicker">' + islName + '</div>'
    + '<h4>' + e.title + '</h4>'
    + (e.carrier ? '<div class="notes-carrier">[' + e.carrier + ']</div>' : '')
    + '<p>' + e.text + '</p>';
}

function generateCave(entry) {
  const W = MAP_W, H = MAP_H;
  map = [];
  for (let y = 0; y < H; y++) {
    map[y] = [];
    for (let x = 0; x < W; x++) {
      map[y][x] = { type: 'rock', solid: true, v: hash2(x, y) };
    }
  }
  const cx = Math.floor(W / 2), cy = Math.floor(H / 2);
  for (let y = 5; y < H - 5; y++) {
    for (let x = 5; x < W - 5; x++) {
      const dx = (x - cx) / 21, dy = (y - cy) / 12;
      if (dx * dx + dy * dy < 0.92 + hash2(x * 1.7, y * 2.3) * 0.22) {
        map[y][x] = { type: 'sand', solid: false, v: hash2(x * 3.1, y * 1.9) };
      }
    }
  }
  reachable = [];
  nodes = [];
  fires = [];
  shelters = [];
  enemies = [];
  walls = [];
  traps = [];
  loreSites = [];
  wreck = null;
  hill = null;
  beacon = null;
  dock = null;
  boat = null;
  storySites = [];
  const siteX = cx * TILE, siteY = (cy - 4) * TILE;
  const caveKey = entry.key;
  const caveNode = STORY_DB[caveKey].main.find(e => e.id === entry.siteId) || STORY_DB[caveKey].main[1];
  storySites.push({
    id: caveNode.id, islandKey: caveKey, name: caveNode.title,
    kind: caveKey === 'mist' ? 'camp' : 'spark',
    title: caveNode.title, carrier: caveNode.carrier,
    text: caveNode.text, x: siteX, y: siteY, found: false
  });
  const cavePartItem = caveKey === 'mist' ? 'coil' : 'spark';
  let partX = siteX + 34, partY = siteY + 30;
  if (!walkableAt(partX, partY)) { partX = siteX; partY = siteY + 34; }
  partSites = [{ id: caveKey + '_part', item: cavePartItem, x: partX, y: partY, islandKey: caveKey, taken: false }];
  // 洞内少量资源
  const addCaveNode = (type, tx, ty) => {
    const t = map[ty] && map[ty][tx];
    if (!t || t.solid) return;
    const def = NODE_DEFS[type];
    nodes.push({
      id: ++nodeId, type, tx, ty,
      x: tx * TILE + TILE / 2, y: ty * TILE + TILE / 2,
      uses: def.uses, maxUses: def.uses, regrowAt: 0, phase: rand() * 6.28
    });
  };
  [[-6, 4, 'rock'], [7, 3, 'rock'], [-8, -2, 'herb'], [9, -3, 'herb']].forEach(([ox, oy, type]) => {
    addCaveNode(type, cx + ox, cy + oy);
  });
  const bx = cx * TILE, by = (cy + 8) * TILE;
  caveBack = { x: bx, y: by };
  state.player.x = bx;
  state.player.y = by;
  camera.x = clamp(bx - VW / 2, 0, Math.max(0, WORLD_W - VW));
  camera.y = clamp(by - VH / 2, 0, Math.max(0, WORLD_H - VH));
  camera.tx = camera.x;
  camera.ty = camera.y;
  caveParticles = [];
  inCave = true;
}

function enterCave() {
  if (!caveEntrance) return;
  caveReturnIsland = state.currentIsland;
  saveCurrentIsland();
  generateCave(caveEntrance);
  state.phase = 'playing';
  log('进洞了', 'good');
  Sfx.playItem();
  refreshQuests();
  updateHUD();
}

function leaveCave() {
  if (!inCave) return;
  const back = caveEntrance;
  inCave = false;
  loadIsland(caveReturnIsland);
  if (back) {
    state.player.x = back.x;
    state.player.y = back.y + 30;
    camera.x = clamp(state.player.x - VW / 2, 0, Math.max(0, WORLD_W - VW));
    camera.y = clamp(state.player.y - VH / 2, 0, Math.max(0, WORLD_H - VH));
    camera.tx = camera.x;
    camera.ty = camera.y;
  }
  log('出洞了', 'good');
}

function nearestLore(maxDist = 60) {
  let best = null, bd = maxDist;
  for (const l of loreSites) {
    if (l.got) continue;
    const d = dist(state.player.x, state.player.y, l.x, l.y);
    if (d < bd) { bd = d; best = l; }
  }
  return best;
}

function collectLore(site) {
  if (!site || site.got) return;
  site.got = true;
  state.lore[site.id] = true;
  state.maxHealth = (state.maxHealth || 100) + 5;
  state.stats.health = clamp(state.stats.health + 5, 0, state.maxHealth);
  floatText(state.player.x, state.player.y - 34, '生命上限+5', '#9ad7d9');
  Sfx.playItem();
  log('档案+1', 'good');
  const carrier = (LORE_INDEX[site.id] && LORE_INDEX[site.id].carrier) || '';
  showStory('ARCHIVE · 档案', site.title, [(carrier ? '<span class="story-carrier">[' + carrier + ']</span>' : '') + site.text]);
}

/* --------------------------- 新手指引 --------------------------- */

const GUIDE_KEY = 'island_guide_v1';
const GUIDE_STEPS = [
  {
    icon: '❤',
    heading: '先盯住五条状态',
    text: '左上角是你的生命、饥饿、口渴、体力和体温。任何一条见底，都会开始掉血。先学会看状态，再谈冒险。',
    tips: [
      '饥饿、口渴、体温归零会持续扣血。',
      '夜晚靠近燃烧的篝火取暖。',
      '流血或吃坏肚子时，点背包里的草药。'
    ]
  },
  {
    icon: '👣',
    heading: '先学会走路和伸手',
    text: '电脑用 WASD 移动、Shift 疾跑；手机用左下摇杆，右下是互动、制作、休息。靠近残骸、资源或木筏，按 E / 点“互动”。',
    tips: [
      '第一件事：搜飞机残骸，拿到黑匣子。',
      '<kbd>E</kbd> 也用于攻击野兽、上木筏、给篝火添柴。',
      '屏幕中央的提示会告诉你现在能做什么。'
    ]
  },
  {
    icon: '🪓',
    heading: '做一把石斧，再做长矛',
    text: '按 Tab 打开生存手册，切到【制作】页。先做石斧提高伐木收益，再做长矛捕鱼和防身。打开手册时游戏时间暂停。',
    tips: [
      '石斧：木材 + 石块 + 纤维。',
      '长矛：木材 + 石块 + 纤维。',
      '水囊能装水带走，也能在火边烧开。'
    ]
  },
  {
    icon: '🔥',
    heading: '天黑前，把火生起来',
    text: '收集木材和石块，在营地建篝火。靠近火堆按 E 添柴；按 R 原地休息。体温太低会掉血，夜里野兽也更凶。',
    tips: [
      '火会吸引野兽，也会让它们不敢靠太近。',
      '庇护所可以睡到清晨。',
      '生水可能让你肠胃炎，椰子最安全。'
    ]
  },
  {
    icon: '📻',
    heading: '离开这里：六座岛与信号',
    text: '拿到黑匣子后，到南岸木筏按 E 打开航海图。依次找回线圈、蓄电池、柴油和点火模块，最后去信号高地组装无线电。',
    tips: [
      '五件部件会占背包，别丢。',
      '在信号高地建烽火台，守住 180 秒。',
      '第 60 / 125 秒各有一波野兽，记得按 E 添柴。'
    ]
  }
];
let guideIndex = 0;

function guideSeen() {
  try { return localStorage.getItem(GUIDE_KEY) === '1'; } catch (e) { return false; }
}

function markGuideSeen() {
  try { localStorage.setItem(GUIDE_KEY, '1'); } catch (e) { /* 忽略 */ }
}

function openGuide(index = 0) {
  if (state.phase !== 'playing' && state.phase !== 'menu') return;
  if (uiModal && uiModal !== 'guide') return;
  resetTouchInput();
  $('quest').classList.remove('mobile-open');
  guideIndex = Math.max(0, Math.min(GUIDE_STEPS.length - 1, Number(index) || 0));
  uiModal = 'guide';
  $('guideModal').classList.remove('hidden');
  renderGuide();
}

function renderGuide() {
  const step = GUIDE_STEPS[guideIndex];
  const total = GUIDE_STEPS.length;
  $('guideStepNo').textContent = String(guideIndex + 1).padStart(2, '0');
  $('guideKicker').textContent = `第 ${guideIndex + 1} / ${total} 步`;
  $('guideIcon').textContent = step.icon;
  $('guideHeading').textContent = step.heading;
  $('guideText').textContent = step.text;
  $('guideTips').innerHTML = step.tips.map(tip => `<li>${tip}</li>`).join('');
  $('guideProgress').innerHTML = GUIDE_STEPS.map((_, i) => `<i class="${i <= guideIndex ? 'on' : ''}"></i>`).join('');
  $('guidePrev').disabled = guideIndex === 0;
  $('guideNext').textContent = guideIndex === total - 1
    ? (state.phase === 'playing' ? '开始求生' : '开始探索')
    : '下一步 →';
}

function closeGuide(markSeen = true) {
  if (uiModal !== 'guide') return;
  $('guideModal').classList.add('hidden');
  uiModal = null;
  if (markSeen) markGuideSeen();
}

function nextGuide() {
  if (guideIndex >= GUIDE_STEPS.length - 1) {
    closeGuide();
    return;
  }
  guideIndex += 1;
  renderGuide();
}

function prevGuide() {
  if (guideIndex <= 0) return;
  guideIndex -= 1;
  renderGuide();
}

/* --------------------------- 主线剧情 --------------------------- */

function showStory(kicker, title, paragraphs, onClose = null) {
  uiModal = 'story';
  storyCloseCallback = onClose;
  resetTouchInput();
  $('quest').classList.remove('mobile-open');
  $('storyKicker').textContent = kicker;
  $('storyTitle').textContent = title;
  $('storyBody').innerHTML = paragraphs.map(p => `<p>${p}</p>`).join('');
  $('storyModal').classList.remove('hidden');
}

function closeStory() {
  if (uiModal !== 'story') return;
  $('storyModal').classList.add('hidden');
  uiModal = null;
  const cb = storyCloseCallback;
  storyCloseCallback = null;
  if (cb) cb();
}

function allStoryParts() {
  return state.story.blackbox && state.story.coil && state.story.battery && state.story.fuel && state.story.spark;
}

function storyPartsFound() {
  return [state.story.blackbox, state.story.coil, state.story.battery, state.story.fuel, state.story.spark].filter(Boolean).length;
}

function missingStoryParts() {
  const missing = [];
  if (!state.story.blackbox) missing.push('黑匣子');
  if (!state.story.coil) missing.push('铜线圈');
  if (!state.story.battery) missing.push('蓄电池');
  if (!state.story.fuel) missing.push('柴油');
  if (!state.story.spark) missing.push('点火模块');
  return missing;
}

function storyTarget() {
  if (inCave) {
    const cs = storySites.find(s => !state.storyNodes[s.id]);
    if (cs) return { x: cs.x, y: cs.y, label: '线索' };
    const cp = partOf(ISLANDS[state.currentIsland].key);
    if (cp) return { x: cp.x, y: cp.y, label: '关键部件' };
  }
  if (beacon) return { x: beacon.x, y: beacon.y, label: '烽火台' };
  const dockTarget = label => dock ? { x: dock.x, y: dock.y, label } : null;
  const key = (ISLANDS[state.currentIsland] || ISLANDS[0]).key;
  const unread = storySites.filter(s => !state.storyNodes[s.id]);
  if (unread.length) {
    if (unread.length === 1 && caveEntrance && unread[0].islandKey === caveEntrance.key) {
      return { x: caveEntrance.x, y: caveEntrance.y, label: '冰洞入口' };
    }
    const near = unread.reduce((a, b) => {
      const da = dist(state.player.x, state.player.y, a.x, a.y);
      const db = dist(state.player.x, state.player.y, b.x, b.y);
      return da <= db ? a : b;
    });
    return { x: near.x, y: near.y, label: '线索' };
  }
  if (caveEntrance && caveEntrance.key === key && !state.storyNodes[caveEntrance.siteId]) {
    return { x: caveEntrance.x, y: caveEntrance.y, label: '冰洞入口' };
  }
  const part = partOf(key);
  if (part) {
    if (!partUnlocked(part)) {
      if (caveEntrance && caveEntrance.key === key) return { x: caveEntrance.x, y: caveEntrance.y, label: '冰洞入口' };
      return { x: part.x, y: part.y, label: '线索' };
    }
    return { x: part.x, y: part.y, label: '关键部件' };
  }
  if (!state.story.blackbox) return wreck ? { x: wreck.x, y: wreck.y, label: '飞机残骸' } : dockTarget('码头');
  if (!state.story.coil) return dockTarget('码头 · 前往雾林岛');
  if (!state.story.battery) return dockTarget('码头 · 前往环礁岛');
  if (!state.story.fuel) return dockTarget('码头 · 前往沉船湾');
  if (!state.story.spark) return dockTarget('码头 · 前往火山岛');
  if (state.currentIsland === 5 && hill) return { x: hill.x, y: hill.y, label: '信号高地' };
  return dockTarget('码头 · 前往信号岛');
}

function nearestStorySite(maxDist = 74) {
  let best = null, bd = maxDist;
  for (const site of storySites) {
    const d = dist(state.player.x, state.player.y, site.x, site.y);
    if (d < bd) { bd = d; best = site; }
  }
  return best;
}

function nodesRead(key) {
  return STORY_DB[key].main.filter(e => state.storyNodes[e.id]).length;
}
function nodesDone(key) {
  return nodesRead(key) >= STORY_DB[key].main.length;
}
function partOf(key) {
  return partSites.find(p => p.islandKey === key && !p.taken) || null;
}
function partUnlocked(part) {
  return !!part && nodesDone(part.islandKey);
}
function collectPart(part) {
  if (!part || part.taken) return;
  if (!nodesDone(part.islandKey)) {
    log('这里空无一物，也许手记里有其他线索。', 'warn');
    return;
  }
  part.taken = true;
  addItem(part.item, 1);
  Sfx.playItem();
  const flag = { blackbox: 'blackbox', coil: 'coil', battery: 'battery', fuel: 'fuel', spark: 'spark' }[part.item];
  if (flag) state.story[flag] = true;
  refreshQuests();
  log('拿到' + ITEMS[part.item].name, 'good');
}

function inspectStorySite(site) {
  const first = !state.storyNodes[site.id];
  if (first) {
    state.storyNodes[site.id] = true;
    site.found = true;
    Sfx.playItem();
    if (nodesDone(site.islandKey)) log('线索齐了', 'good');
  }
  const carrier = site.carrier ? '<span class="story-carrier">[' + site.carrier + ']</span>' : '';
  showStory('CLUE · 线索', site.title, [carrier + site.text], () => refreshQuests());
  refreshQuests();
}

function legacyInspectStorySite(site) {
  if (site.id === 'camp') {
    const first = !state.story.coil;
    if (first) {
      state.story.coil = true;
      state.story.camp = true;
      state.storyNodes.mist_camp = true;
      state.storyNodes.mist_altar = true;
      site.found = true;
      addItem('coil', 1);
      Sfx.playItem();
      refreshQuests();
    }
    showStory('CHAPTER II · 西岸旧营地', '潮线以上的帆布', [
      '你拨开藤蔓，找到一顶塌了半边的帆布帐篷。锅底积着雨水，旁边倒着一台被拆开的旧电台。',
      '电台的铜线圈还完好。压在上面的防水日志只剩最后一页能辨认：',
      '<span class="story-quote">“1987 年，补给船不会再来了。环礁岛东侧的海蚀洞里有备用蓄电池。如果有人看到这些字，把线圈和电池带回信号岛的高地。别在夜里点火，林子里的东西会被光吸引。”</span>',
      first ? '你把铜线圈缠好，塞进背包。日志的字迹被海雾泡得发软，但方向已经很清楚了。' : '你重新读了一遍那页日志。纸页脆得像干枯的叶子。',
      '<span class="story-note">线索更新：西岸营地 · 铜线圈</span>'
    ], () => {
      if (first) {
        log('线圈+1，去环礁', 'good');
        if (allStoryParts()) log('部件齐了', 'good');
      }
    });
  } else if (site.id === 'cave') {
    const first = !state.story.battery;
    if (first) {
      state.story.battery = true;
      state.story.cave = true;
      state.storyNodes.reef_shallow = true;
      state.storyNodes.reef_cave = true;
      site.found = true;
      addItem('battery', 1);
      Sfx.playItem();
      refreshQuests();
    }
    showStory('CHAPTER III · 东侧海蚀洞', '潮水退去之后', [
      '退潮后，岩壁下露出一个半人高的洞口。里面没有宝藏，只有一只用木板垫高的铅酸蓄电池，和几根烧尽的信号棒。',
      '岩壁上刻着一排正字，最后一道只刻了一半。旁边歪歪扭扭地写着：',
      '<span class="story-quote">“电池还有电。线圈在营地。高地能看见航道。撑住。”</span>',
      first ? '你把蓄电池抱起来，比想象中沉。它还有电，足够让一台旧电台再响一次。' : '你摸了摸蓄电池的接线柱。微弱的电流刺了一下指尖。',
      '<span class="story-note">线索更新：东侧海蚀洞 · 蓄电池</span>'
    ], () => {
      if (first) {
        log('电池+1，去沉船湾', 'good');
        if (allStoryParts()) log('部件齐了', 'good');
      }
    });
  } else if (site.id === 'fuel') {
    const first = !state.story.fuel;
    if (first) {
      state.story.fuel = true;
      site.found = true;
      state.storyNodes.cove_bridge = true;
      state.storyNodes.cove_hold = true;
      addItem('fuel', 1);
      Sfx.playItem();
      refreshQuests();
    } else if (!state.story.spareBox) {
      // 隐藏结局的钩子：拿到柴油后回头再搜一次货舱，能找到第二只记录盒
      state.story.spareBox = true;
      addItem('blackbox', 1);
      Sfx.playItem();
      log('又一只记录盒');
    }
    showStory('CHAPTER IV · 沉船湾', '锈红的货舱', [
      '货轮侧躺在礁盘上，船腹被撕开一道口子。潮水在舱里来回撞，发出空洞的回声。',
      '你踩着倾斜的舱壁往下走，找到一只还封着的柴油桶。桶身印着 1987 年的补给编号，和营地日志上的字迹一样旧。',
      '<span class="story-quote">“发电机还能转。缺的是油和点火模块。火山岛的观测站里有备件。别走夜路，蛇会往热的地方聚。”</span>',
      first ? '你把柴油分装进水囊和铁壶。气味刺鼻，但这是信号高地唯一能用的燃料。' : '你检查了一遍油桶，确认没有更多能带走的柴油。',
      '<span class="story-note">线索更新：沉船湾 · 柴油</span>'
    ], () => {
      if (first) {
        log('柴油+1，去火山', 'good');
        if (allStoryParts()) log('部件齐了', 'good');
      }
    });
  } else if (site.id === 'spark') {
    const first = !state.story.spark;
    if (first) {
      state.story.spark = true;
      site.found = true;
      state.storyNodes.ash_station = true;
      state.storyNodes.ash_tunnel = true;
      addItem('spark', 1);
      Sfx.playItem();
      refreshQuests();
    }
    showStory('CHAPTER V · 火山岛', '灰烬里的备件箱', [
      '观测站的铁皮屋顶塌了一半，地上积着黑色的火山灰。每走一步，灰里都会扬起一股硫磺味。',
      '备件箱被压在倒塌的仪器架下面。你拖出箱子，里面躺着一枚用油纸包好的点火模块，还有半张航线图。',
      '<span class="story-quote">“如果信号塔还立着，就把模块接到配电盘上。别在雷暴里上高地。山会先响，然后才是闪电。”</span>',
      first ? '你把点火模块揣进内袋。金属外壳还是温的，像刚从火里拿出来。' : '你重新包好点火模块，确认它没有被火山灰弄湿。',
      '<span class="story-note">线索更新：火山岛 · 点火模块</span>'
    ], () => {
      if (first) {
        log('模块+1，去信号岛', 'good');
        if (allStoryParts()) log('部件齐了', 'good');
      }
    });
  }
}

function storyChapter() {
  const isl = ISLANDS[state.currentIsland] || ISLANDS[0];
  if (beacon) return '终章 · 烽火 · ' + isl.name;
  if (state.story.spark) return '第六章 · 信号 · ' + isl.name;
  if (state.story.fuel) return '第五章 · 火山 · ' + isl.name;
  if (state.story.battery) return '第四章 · 沉船 · ' + isl.name;
  if (state.story.coil) return '第三章 · 环礁 · ' + isl.name;
  if (state.story.blackbox) return '第二章 · 横渡 · ' + isl.name;
  return '第一章 · 残骸 · ' + isl.name;
}

const RAFT_COST = { wood: 15, fiber: 10, canvas: 1 };

function repairRaft() {
  const p = state.player;
  p.dir = Math.atan2(dock.y - p.y, dock.x - p.x);
  if (state.story.raftFixed) { openMap(); return; }
  if (!canPay(RAFT_COST)) {
    log('修筏缺材料', 'warn');
    return;
  }
  pay(RAFT_COST);
  state.story.raftFixed = true;
  log('木筏修好了', 'good');
  floatText(p.x, p.y - 32, '可以出海了', '#9ad7d9');
  refreshQuests();
}

function islandNeed(index) {
  if (!state.story.raftFixed) return '修复木筏';
  const req = islandRequirement(index);
  return req ? req.replace(/^需要/, '') : '';
}

function renderMap() {
  const grid = $('mapGrid');
  grid.innerHTML = ISLANDS.map((isl, i) => {
    const unlocked = islandUnlocked(i);
    const current = state.currentIsland === i;
    const visited = state.visited[i];
    return `<button class="island-card ${current ? 'current' : ''} ${unlocked ? '' : 'locked'}" data-island="${i}" ${unlocked ? '' : 'disabled'}>
      <span class="island-index">0${i + 1}</span>
      <span class="island-name">${isl.name}${current ? '<em>当前位置</em>' : ''}</span>
      <small>${isl.en}</small>
      <p>${unlocked ? isl.intro : '先在【手记】里找到线索，再准备出海。'}</p>
      <span class="island-state">${current ? '停泊中' : visited ? '已探索 · 可再次前往' : unlocked ? '可航行' : '需要：' + islandNeed(i)}</span>
    </button>`;
  }).join('');
}

function travelTo(index) {
  if (index === state.currentIsland) { closeMap(); return; }
  if (beacon) { log('不能离岛', 'warn'); return; }
  if (!state.story.raftFixed) {
    log('需要先修复木筏', 'warn');
    return;
  }
  if (!islandUnlocked(index)) {
    log('需要：' + islandNeed(index), 'warn');
    return;
  }
  startSailing(index);
}

const CAT_ORDER = ['生存', '工具', '防御', '特殊'];
const CAT_OF = { campfire: '生存', shelter: '生存', tea: '生存', splint: '生存', axe: '工具', spear: '工具', waterskin: '工具', torch: '工具', wall: '防御', trap: '防御', beacon: '特殊' };

function recipeLocked(r) {
  if (r.id === 'wall' || r.id === 'trap') return !state.tools.axe;
  if (r.id === 'beacon') return !allStoryParts();
  return false;
}

function renderCraft() {
  const grid = $('craftGrid');
  if (!grid) return;
  let html = '';
  CAT_ORDER.forEach(cat => {
    const rows = RECIPES.filter(r => (CAT_OF[r.id] || '特殊') === cat);
    if (!rows.length) return;
    html += '<div class="craft-cat"><h4>' + cat + '</h4><div class="craft-row">';
    rows.forEach(r => {
      const locked = recipeLocked(r);
      const owned = !!(r.once && state.tools[r.id]);
      const nearFire = litFireNear(125);
      const can = !locked && canPay(r.cost) && !owned && (r.id !== 'beacon' || nearHill()) && (r.id !== 'tea' || nearFire);
      const name = locked ? '？？？' : r.name;
      const desc = locked ? '继续探索以解锁图纸' : r.desc;
      const label = owned ? '已拥有' : (locked ? '未解锁' : (r.id === 'tea' && !litFireNear(125)) ? '需要篝火' : (r.kind === '建筑' ? '建造' : '制作'));
      html += '<div class="craft-card' + (locked ? ' locked' : '') + '">'
        + '<div class="craft-top"><div class="craft-icon">' + (locked ? '❓' : r.icon) + '</div>'
        + '<div><span class="craft-name">' + name + '</span><span class="craft-type">' + r.kind + '</span></div></div>'
        + '<p class="craft-desc">' + desc + '</p>'
        + (locked ? '' : '<div class="craft-cost">' + costText(r.cost) + '</div>')
        + '<button class="craft-btn" data-craft="' + r.id + '" ' + (can ? '' : 'disabled') + '>' + label + '</button></div>';
    });
    html += '</div></div>';
  });
  grid.innerHTML = html;
}

function craft(id) {
  const r = RECIPES.find(x => x.id === id);
  if (!r || state.phase !== 'playing') return;
  if (r.once && state.tools[id]) { log('已经有了'); return; }
  if (id === 'beacon' && beacon) { log('烽火台已建'); return; }
  if (id === 'beacon' && !nearHill()) { log('得在高地上建', 'warn'); return; }
  if (id === 'beacon' && missingStoryParts().length) {
    log('缺部件', 'warn');
    return;
  }
  // 栅栏/陷阱需要石斧才能建造
  if ((id === 'wall' || id === 'trap') && !state.tools.axe) {
    log('需要一把石斧才能砍伐木材建造', 'warn');
    return;
  }
  if (id === 'tea') {
    if (!litFireNear(125)) { log('需要篝火', 'warn'); return; }
    if (!canPay(r.cost)) { log('缺材料', 'bad'); return; }
    pay(r.cost);
    addItem('tea', 1);
    closeBook();
    log('茶煮好了', 'good');
    return;
  }
  if (!canPay(r.cost)) { log('缺材料', 'bad'); return; }

  if (id === 'axe' || id === 'spear' || id === 'waterskin') {
    pay(r.cost);
    state.tools[id] = true;
    state.crafted[id] = true;
    state.toolDur[id] = state.toolMaxDur[id];
    log(`做出了${r.name}`);
    renderToolBadges();
    renderCraft();
    return;
  }

  if (id === 'torch') {
    pay(r.cost);
    state.tools.torch = true;
    log('火把点亮了');
    renderToolBadges();
    renderCraft();
    return;
  }

  if (id === 'beacon') {
    openEndingChoice();
    return;
  }

  pay(r.cost);
  const spot = buildSpot();
  if (id === 'campfire') {
    fires.push({ x: spot.x, y: spot.y, fuel: 45 });
    log('篝火点燃', 'good');
  } else if (id === 'shelter') {
    shelters.push({ x: spot.x, y: spot.y });
    log('庇护所搭好', 'good');
  } else if (id === 'wall') {
    walls.push({ x: spot.x, y: spot.y, hp: 10, maxHp: 10, rot: state.player.dir });
    damageTool('axe', 2);
    log('栅栏立起来', 'good');
  } else if (id === 'trap') {
    traps.push({ x: spot.x, y: spot.y, armed: true });
    damageTool('axe', 2);
    log('陷阱埋好了', 'good');
  } else if (id === 'splint') {
    addItem('splint', 1);
    log('夹板做好了', 'good');
  }
  closeCraft();
}

function buildSpot() {
  const p = state.player;
  let x = p.x + Math.cos(p.dir) * 48;
  let y = p.y + Math.sin(p.dir) * 48;
  if (!walkableAt(x, y)) { x = p.x; y = p.y + 18; }
  return { x, y };
}

function tryBuildBeacon() {
  const cost = RECIPES.find(r => r.id === 'beacon').cost;
  if (!nearHill()) { log('站上高地再建', 'warn'); return; }
  if (missingStoryParts().length) {
    log('缺部件', 'warn');
    return;
  }
  if (!canPay(cost)) { log('缺材料', 'bad'); return; }
  openEndingChoice();
}

function buildBeacon() {
  if (beacon) return;
  if (!hill) { log('不在高地', 'warn'); return; }
  if (missingStoryParts().length) {
    log('缺部件', 'warn');
    return;
  }
  const cost = RECIPES.find(r => r.id === 'beacon').cost;
  pay(cost);
  removeItem('blackbox', 1);
  removeItem('coil', 1);
  removeItem('battery', 1);
  removeItem('fuel', 1);
  removeItem('spark', 1);
  state.story.radio = true;
  state.storyNodes.signal_tower = true;
  beacon = {
    x: hill.x, y: hill.y, fuel: 50, progress: 0,
    emptyWarned: false
  };
  state.hillFound = true;
  if (uiModal === 'craft') closeCraft();
  log('无线电通电', 'good');
  log('烽火升起', 'good');
  log('守 ' + RESCUE_TIME + ' 秒', 'warn');
  spawnBeaconAttackers();
  refreshQuests();
  saveGame();
}

function spawnAround(types, center, radius) {
  let spawned = 0;
  types.forEach((type, i) => {
    const angle = i * (Math.PI * 2 / types.length) + rand() * 0.7;
    for (let attempt = 0; attempt < 10; attempt++) {
      const a = angle + attempt * 0.42;
      const x = center.x + Math.cos(a) * radius;
      const y = center.y + Math.sin(a) * radius;
      if (walkableAt(x, y)) {
        addEnemy(type, x, y);
        spawned++;
        break;
      }
    }
  });
  return spawned;
}

function spawnBeaconAttackers() {
  if (!hill) return;
  const spawned = spawnAround(['boar', 'snake', 'boar', 'boar', 'snake'], hill, 190);
  if (spawned) log('野兽围过来了', 'bad');
}

function spawnBeaconWave(types, radius = 230) {
  if (!hill) return;
  const spawned = spawnAround(types, hill, radius);
  if (spawned) log('野兽又来了', 'bad');
}

function spawnNightHunt() {
  const spawned = spawnAround(['boar', 'snake'], state.player, 280);
  if (spawned) log('天黑，小心', 'bad');
}

function toggleRest() {
  if (state.phase !== 'playing' || uiModal) return;
  if (state.resting) {
    state.resting = false;
    log('继续走');
    return;
  }
  if (litFireNear() || nearestShelter(90)) {
    state.resting = true;
    log('休息中');
  } else {
    log('这里太冷', 'warn');
  }
}

/* --------------------------- 移动与更新 --------------------------- */

function walkableAt(x, y) {
  if (x < 10 || y < 10 || x > WORLD_W - 10 || y > WORLD_H - 10) return false;
  const points = [[-8, -6], [8, -6], [-8, 6], [8, 6], [0, 0]];
  for (const [ox, oy] of points) {
    const tx = Math.floor((x + ox) / TILE);
    const ty = Math.floor((y + oy) / TILE);
    if (!map[ty] || !map[ty][tx] || map[ty][tx].solid) return false;
  }
  return true;
}

function updatePlayer(dt) {
  const p = state.player;
  let dx = 0, dy = 0;
  if (keys.has('KeyW') || keys.has('ArrowUp')) dy -= 1;
  if (keys.has('KeyS') || keys.has('ArrowDown')) dy += 1;
  if (keys.has('KeyA') || keys.has('ArrowLeft')) dx -= 1;
  if (keys.has('KeyD') || keys.has('ArrowRight')) dx += 1;
  if (touchInput.active) {
    dx += touchInput.x;
    dy += touchInput.y;
  }
  let len = Math.hypot(dx, dy);
  const moving = len > 0.08;
  if (moving && state.resting) state.resting = false;
  if (!moving) {
    p.moving = false;
    return;
  }
  if (len > 1) {
    dx /= len;
    dy /= len;
    len = 1;
  }
  dx /= Math.max(len, 0.0001);
  dy /= Math.max(len, 0.0001);
  let speed = 118 * Math.min(1, len) * (state.buffSpeed > 0 ? 1.2 : 1);
  const sprint = (keys.has('ShiftLeft') || keys.has('ShiftRight') || touchSprint) && state.stats.energy > 2 && len > 0.5 && !state.fracture;
  if (sprint) speed = 178 * Math.min(1, len);
  const baseWalk = speed;
  let slowMul = 1;
  if (state.poison > 0) slowMul = Math.min(slowMul, 0.8);
  if (state.fracture && state.stats.warmth < 20) slowMul = Math.min(slowMul, 0.6);
  speed *= slowMul;
  // 多重减益不乘算到底：保底 40% 基础移速
  speed = Math.max(speed, baseWalk * 0.4);
  if (state.stats.energy <= 0) speed *= 0.7;
  if (state.resting) speed *= 0.5;
  if (state.hellMode) speed *= 2;
  const nx = p.x + dx * speed * dt;
  if (walkableAt(nx, p.y)) p.x = nx;
  const ny = p.y + dy * speed * dt;
  if (walkableAt(p.x, ny)) p.y = ny;
  p.dir = Math.atan2(dy, dx);
  p.moving = true;
  p.walk += dt * (sprint ? 15 : 10);
  if (sprint) state.stats.energy = clamp(state.stats.energy - dt * (state.bleed > 0 ? 1.6 : 0.8), 0, 100);
  if (sprint && state.bleed > 0) {
    state.bleed = Math.max(0, state.bleed - dt * 1.2);
    state.stats.health = clamp(state.stats.health - dt * 0.5, 0, state.maxHealth);
  }
  if (state.fracture) {
    state.pantCd = Math.max(0, (state.pantCd || 0) - dt);
    if (state.pantCd <= 0 && Math.random() < dt * 0.9) {
      state.pantCd = 2.2;
      state.stats.energy = clamp(state.stats.energy - 1.5, 0, 100);
      floatText(p.x, p.y - 34, '喘…', '#c9b18a');
    }
  }
}

function updateStats(dt) {
  const s = state.stats;
  const night = isNight();
  const rain = state.weather === 'rain' || state.weather === 'storm';
  const storm = state.weather === 'storm';
  let hungerRate = 0.338;
  let thirstRate = 0.481;
  if (rain) thirstRate *= 0.68;
  if (state.resting) { hungerRate *= 1.25; thirstRate *= 1.25; }
  s.hunger = clamp(s.hunger - hungerRate * dt, 0, 100);
  s.thirst = clamp(s.thirst - thirstRate * dt, 0, 100);

  const inCombat = enemies.some(e => !e.dead && dist(state.player.x, state.player.y, e.x, e.y) < e.aggro);
  const sprinting = keys.has('ShiftLeft') || keys.has('ShiftRight') || touchSprint;
  const regenMul = s.warmth < 20 ? 0.25 : 1;
  const energyCap = (s.hunger <= 0 || s.thirst <= 0) ? 50 : 100;
  if (state.resting) s.energy = clamp(s.energy + 8 * regenMul * dt, 0, energyCap);
  else if (inCombat) {
    s.energy = clamp(s.energy - (state.player.moving ? 0.23 : 0.035) * dt, 0, 100);
  } else if (state.player.moving && sprinting) {
    /* 疾跑消耗在 updatePlayer 里 */
  } else {
    s.energy = clamp(s.energy + 0.15 * regenMul * dt, 0, energyCap);
  }
  if (s.hunger <= 0 || s.thirst <= 0) s.energy = Math.min(s.energy, 50);

  // 保暖范围缩小：必须贴着篝火/庇护所
  const shel = nearestShelter(90);
  const nearFire = litFireNear(125);
  if (nearFire) {
    s.warmth = clamp(s.warmth + 11 * dt, 0, 100);
  } else if (night) {
    // 夜晚：掉温翻倍；有庇护所减半，风暴再加速
    let rate = shel ? 0.32 : 0.80;
    if (storm) rate += 0.34;
    s.warmth = clamp(s.warmth - rate * dt, 0, 100);
  } else if (rain) {
    s.warmth = clamp(s.warmth - 0.25 * dt, 0, 100);  // 白天淋雨缓慢失温
  } else {
    s.warmth = clamp(s.warmth + 0.7 * dt, 0, 100);   // 晴天白昼自然回暖
  }

  if (s.warmth < 20) s.health -= (1.0 + (20 - s.warmth) * 0.025) * dt;
  if (s.warmth <= 0) s.health -= 0.9 * dt;
  if (s.hunger <= 0) s.health -= 0.75 * dt;
  if (s.thirst <= 0) s.health -= 1.15 * dt;
  if (s.energy <= 0) s.health -= 0.22 * dt;
  if (state.sick) { s.health -= 0.23 * dt; s.energy = clamp(s.energy - 0.07 * dt, 0, 100); }
  if (!state.sick && s.hunger > 55 && s.thirst > 55 && s.warmth > 55 && s.health < 100) s.health += 0.025 * dt;
  s.health = clamp(s.health, 0, state.maxHealth);

  // 状态警告
  const warn = (key, condition, text) => {
    if (condition && !state.warnings[key] && state.phase === 'playing') {
      state.warnings[key] = true;
      log(text, 'bad');
    } else if (!condition) state.warnings[key] = false;
  };
  warn('hunger', s.hunger < 20, '你的胃在抽搐。再不吃东西，身体会撑不住。');
  warn('thirst', s.thirst < 20, '喉咙像被沙子磨过。必须找水。');
  warn('warmth', s.warmth < 25, '你开始控制不住地发抖。靠近火源取暖。');
  warn('health', s.health < 30, '视野开始发黑。你需要休息、食物，或者治疗。');
}

function updateRocks(dt) {
  const ash = (ISLANDS[state.currentIsland] || ISLANDS[0]).key === 'ash';
  if (!ash) { rocks = []; return; }
  state.rockTimer -= dt;
  if (state.rockTimer <= 0) {
    state.rockTimer = 15;
    const p = state.player;
    const a = rand() * Math.PI * 2;
    const d = 60 + rand() * 140;
    rocks.push({ x: p.x + Math.cos(a) * d, y: p.y + Math.sin(a) * d, t: 2, r: 58, hit: false });
  }
  for (const rk of rocks) {
    rk.t -= dt;
    if (rk.t <= 0 && !rk.hit) {
      rk.hit = true;
      state.shake = Math.max(state.shake, 0.6);
      state.hurt = Math.max(state.hurt, 0.95);
      Sfx.chop();
      if (dist(state.player.x, state.player.y, rk.x, rk.y) < rk.r) hurtPlayer(15, '落石');
      enemies.forEach(e => {
        if (e.dead) return;
        if (dist(e.x, e.y, rk.x, rk.y) < rk.r) {
          e.hp -= 15;
          e.hitFlash = 0.3;
          if (e.hp <= 0) e.dead = true;
        }
      });
      log('落石！', 'bad');
    }
  }
  rocks = rocks.filter(rk => rk.t > -0.5);
}

function updateSanity(dt) {
  const night = isNight();
  const lit = litFireNear(125) || state.tools.torch;
  if (night && !lit && !state.escapeMode) state.sanityTimer += dt;
  else state.sanityTimer = 0;
  state.sanityOn = state.sanityTimer > 30;
  if (state.sanityTimer >= 60 && state.phase === 'playing') {
    showEndModal('D');
    return;
  }
  if (state.sanityOn) {
    state.heartbeatT = (state.heartbeatT || 0) - dt;
    if (state.heartbeatT <= 0) {
      state.heartbeatT = 1.15;
      Sfx.heartbeat();
    }
  }
}

function drawSanity() {
  if (!state.sanityOn) return;
  const w = VW, h = VH;
  const pulse = 0.5 + Math.sin(tNow * 3.1) * 0.2;
  ctx.save();
  ctx.strokeStyle = 'rgba(0,0,0,' + pulse + ')';
  ctx.lineWidth = 9;
  ctx.lineCap = 'round';
  for (let i = 0; i < 6; i++) {
    const side = i % 2 === 0 ? 0 : w;
    const dir = i % 2 === 0 ? 1 : -1;
    const baseY = h * (0.15 + 0.13 * i);
    const sway = Math.sin(tNow * (1.3 + i * 0.17) + i) * 40;
    ctx.beginPath();
    ctx.moveTo(side - dir * 30, baseY);
    ctx.bezierCurveTo(side + dir * 90, baseY + sway, side + dir * 150, baseY - 90 + sway, side + dir * 210, baseY + 40 + sway);
    ctx.stroke();
  }
  ctx.restore();
}

function updateSuffocation(dt) {
  const dark = inCargoHold() && !state.tools.torch;
  if (!dark) {
    if (state.suffocate) unlockAchievement('dark_walker', '摸黑走出货舱');
    state.cargoTimer = 0;
    state.suffocate = false;
    return;
  }
  state.cargoTimer += dt;
  if (state.cargoTimer <= 10) return;
  if (!state.suffocate) {
    state.suffocate = true;
    log('太黑了，你需要火把！', 'bad');
  }
  // 窒息：每秒 2 点，但最低保留 1 点血——摸黑走出去就有救
  state.stats.health = Math.max(1, state.stats.health - dt * 2);
}

function update(dt) {
  if (state.phase === 'sailing') { updateSailing(dt); return; }
  state.gameTime += dt;
  state.clock += dt * 2.5;
  if (state.clock >= 1440) { state.clock -= 1440; state.day++; }
  state.fishCd = Math.max(0, state.fishCd - dt);
  state.buffSpeed = Math.max(0, (state.buffSpeed || 0) - dt);
  // 每 30 秒自动存档
  state.saveTimer = (state.saveTimer || 0) + dt;
  if (state.saveTimer >= 30) {
    state.saveTimer = 0;
    saveGame();
  }

  if (state.weatherTimer > 0) state.weatherTimer -= dt;
  else changeWeather();
  state.flash = Math.max(0, state.flash - dt * 2.5);
  state.hurt = Math.max(0, state.hurt - dt * 1.7);
  state.invuln = Math.max(0, state.invuln - dt);
  state.attackCd = Math.max(0, state.attackCd - dt);
  state.shake = Math.max(0, state.shake - dt * 2.6);
  if (state.weather === 'storm' && Math.random() < dt * 0.35) state.flash = 1;

  if (state.bleed > 0) {
    state.bleed = Math.max(0, state.bleed - dt);
    state.stats.health = clamp(state.stats.health - dt * 0.85, 0, state.maxHealth);
    if (state.stats.health <= 0) { endGame(false); return; }
  }

  // 中毒：5 秒，每秒 0.5 血（草药可解）
  if (state.poison > 0) {
    state.poison = Math.max(0, state.poison - dt);
    state.stats.health = clamp(state.stats.health - dt * 0.5, 0, state.maxHealth);
    if (state.stats.health <= 0) { endGame(false); return; }
  }

  if (state.stats.energy <= 0) {
    if (!state.exhaustedLogged) {
      state.exhaustedLogged = true;
      log('精疲力竭！你需要吃东西或回营地休息。', 'bad');
    }
    state.pantT = (state.pantT || 0) - dt;
    if (state.pantT <= 0) {
      state.pantT = 2.4;
      Sfx.pant();
    }
  } else if (state.stats.energy > 10) {
    state.exhaustedLogged = false;
  }
  if (state.day >= 10) unlockAchievement('survivor', '活过 10 天');
  updateRocks(dt);
  updateSuffocation(dt);
  updateParticles(dt);
  if (caveEntrance && !inCave) {
    if (Math.random() < dt * 8) capPush(caveParticles, { x: caveEntrance.x + (Math.random() * 40 - 20), y: caveEntrance.y + 6, vy: -14 - Math.random() * 16, life: 1.6 }, CAP_MIST);
    caveParticles.forEach(p => { p.y += p.vy * dt; p.life -= dt; });
    caveParticles = caveParticles.filter(p => p.life > 0);
  }
  Sfx.ambientTick(!!state.tools.torch || litFireNear());

  updatePlayer(dt);
  updateEnemies(dt);
  updateProjectiles(dt);
  updateStats(dt);
  if (isNight() && state.nightWave !== state.day) {
    state.nightWave = state.day;
    if (!(state.resting && nearestShelter(90))) spawnNightHunt();
  }
  // 每晚 21:00 野人夜袭
  const hr = state.clock / 60;
  if (isNight() && hr >= 21 && state.nightRaidDay !== state.day) {
    state.nightRaidDay = state.day;
    spawnRaid();
  }
  updateSanity(dt);

  // 最终撤离：120 秒倒计时 + 地狱刷怪
  if (state.escapeMode) {
    state.escapeTimer -= dt;
    updateEscapeHud();
    state.hellSpawnT = (state.hellSpawnT || 0) - dt;
    if (state.hellSpawnT <= 0) {
      state.hellSpawnT = 2;
      const pool = ['savage', 'savage', 'boar', 'thrower', 'elite'];
      spawnAround([pool[Math.floor(rand() * pool.length)]], state.player, 420);
    }
    if (state.escapeTimer <= 0) {
      endGame(false, {
        kicker: 'ABANDONED · 被抛弃的人',
        title: '被抛弃的人',
        text: '救援小艇在 120 秒后熄了灯，掉头消失在海雾里。'
      });
      return;
    }
  }

  fires.forEach(f => {
    if (f.fuel > 0) {
      f.fuel = Math.max(0, f.fuel - dt * (state.weather === 'rain' ? 1.35 : state.weather === 'storm' ? 1.6 : 1));
    }
  });

  nodes.forEach(n => {
    if (n.uses <= 0 && n.regrowAt > 0 && state.gameTime >= n.regrowAt) {
      n.uses = n.maxUses;
      n.regrowAt = 0;
    }
  });

  if (beacon) {
    if (beacon.fuel > 0) {
      beacon.fuel = Math.max(0, beacon.fuel - dt);
      beacon.progress = Math.min(RESCUE_TIME, beacon.progress + dt);
      beacon.emptyWarned = false;
      if (beacon.progress > 60 && state.beaconWave < 1) {
        state.beaconWave = 1;
        spawnBeaconWave(['boar', 'snake', 'boar']);
      } else if (beacon.progress > 125 && state.beaconWave < 2) {
        state.beaconWave = 2;
        spawnBeaconWave(['boar', 'boar', 'snake', 'snake'], 250);
      }
    } else if (!beacon.emptyWarned) {
      beacon.emptyWarned = true;
      log('火灭了！', 'bad');
    }
    if (beacon.progress >= RESCUE_TIME && state.phase === 'playing' && !state.escapeMode) {
      startEscape();
      return;
    }
  }

  if (!state.hillFound && hill && dist(state.player.x, state.player.y, hill.x, hill.y) < 190) {
    state.hillFound = true;
    state.storyNodes.signal_letter = true;
    log('到高地了', 'good');
  }

  state.floats.forEach(f => { f.y -= 26 * dt; f.life -= dt; });
  state.floats = state.floats.filter(f => f.life > 0);

  camera.tx = clamp(state.player.x - VW / 2, 0, Math.max(0, WORLD_W - VW));
  camera.ty = clamp(state.player.y - VH / 2, 0, Math.max(0, WORLD_H - VH));
  camera.x += (camera.tx - camera.x) * Math.min(1, dt * 7);
  camera.y += (camera.ty - camera.y) * Math.min(1, dt * 7);

  if (state.stats.health <= 0 && state.phase === 'playing') endGame(false);
}

/* --------------------------- 绘制：世界 --------------------------- */

function drawTiles() {
  const x0 = Math.max(0, Math.floor(camera.x / TILE) - 1);
  const y0 = Math.max(0, Math.floor(camera.y / TILE) - 1);
  const x1 = Math.min(MAP_W - 1, Math.ceil((camera.x + VW) / TILE) + 1);
  const y1 = Math.min(MAP_H - 1, Math.ceil((camera.y + VH) / TILE) + 1);
  const hour = state.clock / 60;
  const daylight = hour >= 7 && hour < 17.5;

  for (let y = y0; y <= y1; y++) {
    for (let x = x0; x <= x1; x++) {
      const t = map[y][x];
      const px = x * TILE, py = y * TILE;
      const v = t.v;
      if (t.type === 'deep') {
        ctx.fillStyle = '#0b3d55';
        ctx.fillRect(px, py, TILE + 1, TILE + 1);
        ctx.strokeStyle = 'rgba(66,143,162,.18)';
        ctx.lineWidth = 1;
        const waveY = py + 8 + Math.sin(tNow * 0.9 + x * 0.7 + y * 0.4) * 4;
        ctx.beginPath();
        ctx.moveTo(px + 4 + v * 8, waveY);
        ctx.quadraticCurveTo(px + 16, waveY - 3, px + 27, waveY);
        ctx.stroke();
      } else if (t.type === 'shallow') {
        ctx.fillStyle = '#257e93';
        ctx.fillRect(px, py, TILE + 1, TILE + 1);
        const foam = 0.5 + 0.5 * Math.sin(tNow * 1.4 + x * 0.9 + y * 0.5);
        ctx.fillStyle = `rgba(190,232,230,${0.07 + foam * 0.08})`;
        ctx.fillRect(px + 3, py + 5 + v * 9, 20 + v * 7, 2);
        ctx.fillStyle = 'rgba(129,198,197,.12)';
        ctx.fillRect(px, py, TILE + 1, 2);
        if (daylight && v > 0.72) {
          ctx.fillStyle = `rgba(235,245,218,${0.05 + v * 0.06})`;
          ctx.fillRect(px + 7 + v * 12, py + 10 + hash2(x, y + 4) * 12, 5, 1);
        }
      } else if (t.type === 'sand') {
        const shade = 0.94 + v * 0.06;
        ctx.fillStyle = `rgb(${Math.floor(216 * shade)},${Math.floor(198 * shade)},${Math.floor(150 * shade)})`;
        ctx.fillRect(px, py, TILE + 1, TILE + 1);
        if (v > 0.45) {
          ctx.fillStyle = 'rgba(126,104,68,.18)';
          ctx.fillRect(px + 5 + v * 14, py + 8 + hash2(x, y + 2) * 18, 2, 1);
          ctx.fillRect(px + 20 - v * 9, py + 22 - v * 10, 1, 1);
        }
        if (v > 0.86) {
          ctx.strokeStyle = 'rgba(248,232,200,.55)';
          ctx.lineWidth = 1;
          ctx.beginPath();
          ctx.arc(px + 8 + v * 6, py + 24 - v * 9, 2.2, Math.PI, Math.PI * 1.9);
          ctx.stroke();
        }
        // 潮线泡沫
        const up = y > 0 ? map[y - 1][x] : null;
        if (up && (up.type === 'shallow' || up.type === 'deep')) {
          ctx.fillStyle = 'rgba(232,240,220,.22)';
          ctx.fillRect(px, py, TILE + 1, 2);
        }
      } else if (t.type === 'grass') {
        const shade = 0.92 + v * 0.12;
        ctx.fillStyle = `rgb(${Math.floor(100 * shade)},${Math.floor(141 * shade)},${Math.floor(78 * shade)})`;
        ctx.fillRect(px, py, TILE + 1, TILE + 1);
        ctx.strokeStyle = `rgba(46,78,42,${0.18 + v * 0.12})`;
        ctx.lineWidth = 1;
        const gx = px + 8 + v * 14, gy = py + 12 + hash2(y, x) * 12;
        ctx.beginPath(); ctx.moveTo(gx, gy + 5); ctx.lineTo(gx + 2, gy); ctx.moveTo(gx + 4, gy + 5); ctx.lineTo(gx + 6, gy + 1); ctx.stroke();
        if (v > 0.72) {
          ctx.fillStyle = v > 0.9 ? 'rgba(224,196,116,.5)' : 'rgba(214,224,170,.35)';
          ctx.beginPath(); ctx.arc(px + 22 - v * 5, py + 9 + hash2(y, x + 3) * 15, 1.2, 0, Math.PI * 2); ctx.fill();
        }
      } else if (t.type === 'jungle') {
        const shade = 0.82 + v * 0.14;
        ctx.fillStyle = `rgb(${Math.floor(57 * shade)},${Math.floor(94 * shade)},${Math.floor(57 * shade)})`;
        ctx.fillRect(px, py, TILE + 1, TILE + 1);
        ctx.fillStyle = 'rgba(23,51,31,.22)';
        ctx.beginPath();
        ctx.ellipse(px + 10 + v * 14, py + 12 + hash2(x, y) * 12, 7, 3, v * 3, 0, Math.PI * 2);
        ctx.fill();
        ctx.fillStyle = 'rgba(113,151,86,.22)';
        ctx.fillRect(px + 20, py + 6, 5, 2);
        if (v > 0.8) {
          ctx.strokeStyle = 'rgba(126,164,93,.32)'; ctx.lineWidth = 1;
          ctx.beginPath();
          ctx.moveTo(px + 5, py + 27); ctx.quadraticCurveTo(px + 10, py + 17, px + 15, py + 24);
          ctx.moveTo(px + 10, py + 24); ctx.quadraticCurveTo(px + 15, py + 14, px + 20, py + 22);
          ctx.stroke();
        }
      } else if (t.type === 'rock') {
        ctx.fillStyle = '#777b70';
        ctx.fillRect(px, py, TILE + 1, TILE + 1);
        ctx.fillStyle = 'rgba(48,54,50,.24)';
        ctx.beginPath();
        ctx.moveTo(px + 2, py + 20);
        ctx.lineTo(px + 12 + v * 8, py + 4);
        ctx.lineTo(px + 29, py + 13);
        ctx.lineTo(px + 22, py + 29);
        ctx.lineTo(px + 7, py + 28);
        ctx.closePath(); ctx.fill();
        ctx.strokeStyle = 'rgba(196,201,184,.2)';
        ctx.beginPath(); ctx.moveTo(px + 10, py + 8); ctx.lineTo(px + 20, py + 15); ctx.stroke();
      } else if (t.type === 'pond') {
        ctx.fillStyle = '#286d7d';
        ctx.fillRect(px, py, TILE + 1, TILE + 1);
        const shimmer = 0.5 + 0.5 * Math.sin(tNow * 1.6 + x + y * 0.7);
        ctx.strokeStyle = `rgba(164,225,222,${0.10 + shimmer * 0.13})`;
        ctx.beginPath();
        ctx.moveTo(px + 4, py + 12 + v * 8);
        ctx.quadraticCurveTo(px + 16, py + 9 + v * 8, px + 28, py + 12 + v * 8);
        ctx.stroke();
      }
    }
  }
}

function drawHillMarker() {
  if (!hill || beacon) return;
  const x = hill.x, y = hill.y;
  const pulse = 0.5 + 0.5 * Math.sin(tNow * 2);
  ctx.save();
  ctx.translate(x, y);
  ctx.strokeStyle = `rgba(228,163,83,${0.22 + pulse * 0.25})`;
  ctx.lineWidth = 1.5;
  ctx.beginPath(); ctx.ellipse(0, 2, 45 + pulse * 4, 28 + pulse * 3, 0, 0, Math.PI * 2); ctx.stroke();
  ctx.strokeStyle = 'rgba(228,163,83,.15)';
  ctx.beginPath(); ctx.ellipse(0, 2, 62, 39, 0, 0, Math.PI * 2); ctx.stroke();
  // 石堆
  ctx.fillStyle = '#5b5d52';
  for (const [ox, oy, r] of [[-9, 1, 6], [4, 0, 7], [11, 3, 5], [-2, -7, 5], [5, -8, 4]]) {
    ctx.beginPath(); ctx.ellipse(ox, oy, r, r * 0.7, 0, 0, Math.PI * 2); ctx.fill();
  }
  // 旗杆
  ctx.strokeStyle = '#7c6243';
  ctx.lineWidth = 3;
  ctx.beginPath(); ctx.moveTo(0, -4); ctx.lineTo(0, -58); ctx.stroke();
  ctx.fillStyle = '#c86845';
  ctx.beginPath();
  ctx.moveTo(1, -56);
  ctx.lineTo(28 + Math.sin(tNow * 2) * 3, -49);
  ctx.lineTo(1, -41);
  ctx.closePath(); ctx.fill();
  ctx.fillStyle = 'rgba(242,216,166,.86)';
  ctx.font = '8px "Microsoft YaHei",sans-serif';
  ctx.textAlign = 'center';
  ctx.fillText('信号高地', 0, 22);
  ctx.restore();
}

function drawNode(n) {
  const def = NODE_DEFS[n.type];
  const depleted = n.uses <= 0;
  if (n.type === 'driftwood' && depleted) return;
  const x = n.x, y = n.y;
  const sway = Math.sin(tNow * 1.2 + n.phase) * 1.6;
  ctx.save();
  ctx.translate(x, y);

  if (n.type === 'palm') {
    drawShadow(0, 2, 20, 7);
    if (depleted) { drawStump('#6f4d32'); ctx.restore(); return; }
    ctx.strokeStyle = '#785336';
    ctx.lineWidth = 5;
    ctx.beginPath();
    ctx.moveTo(0, 2);
    ctx.quadraticCurveTo(-9, -25, -4 + sway, -50);
    ctx.stroke();
    ctx.strokeStyle = '#9a6d43';
    ctx.lineWidth = 2;
    ctx.beginPath(); ctx.moveTo(-1, 0); ctx.quadraticCurveTo(-9, -24, -4 + sway, -48); ctx.stroke();
    const crownX = -4 + sway, crownY = -50;
    for (let i = 0; i < 7; i++) {
      const a = -Math.PI + i * (Math.PI * 2 / 7);
      ctx.strokeStyle = i % 2 ? '#3f7448' : '#4d8250';
      ctx.lineWidth = 5;
      ctx.beginPath();
      ctx.moveTo(crownX, crownY);
      const ex = crownX + Math.cos(a) * 28, ey = crownY + Math.sin(a) * 14 + 6;
      ctx.quadraticCurveTo(crownX + Math.cos(a) * 16, crownY + Math.sin(a) * 7 - 8, ex, ey);
      ctx.stroke();
    }
    ctx.fillStyle = '#3e5e33';
    ctx.beginPath(); ctx.arc(crownX, crownY, 5, 0, Math.PI * 2); ctx.fill();
    if (n.uses > 0) {
      ctx.fillStyle = '#5a4028';
      ctx.beginPath(); ctx.arc(crownX - 4, crownY + 5, 3.5, 0, Math.PI * 2); ctx.arc(crownX + 3, crownY + 7, 3, 0, Math.PI * 2); ctx.fill();
    }
  } else if (n.type === 'tree') {
    drawShadow(0, 3, 24, 8);
    if (depleted) { drawStump('#5d4631'); ctx.restore(); return; }
    ctx.strokeStyle = '#584330';
    ctx.lineWidth = 7;
    ctx.beginPath(); ctx.moveTo(0, 2); ctx.lineTo(sway, -27); ctx.stroke();
    const colors = ['#2e5739', '#376443', '#426f48'];
    for (let i = 0; i < 4; i++) {
      ctx.fillStyle = colors[i % 3];
      ctx.beginPath();
      ctx.arc(sway + [-13, 8, -2, 15][i], -42 + [4, 1, -9, 9][i], 16 - i * 1.5, 0, Math.PI * 2);
      ctx.fill();
    }
    ctx.fillStyle = 'rgba(150,184,116,.18)';
    ctx.beginPath(); ctx.arc(sway - 4, -48, 11, 0, Math.PI * 2); ctx.fill();
  } else if (n.type === 'bush') {
    drawShadow(0, 2, 15, 5);
    if (depleted) {
      ctx.strokeStyle = '#4d5f3a'; ctx.lineWidth = 2;
      ctx.beginPath(); ctx.moveTo(-8, 0); ctx.lineTo(0, -9); ctx.lineTo(8, 0); ctx.stroke();
      ctx.restore(); return;
    }
    ctx.fillStyle = '#3f6a43';
    ctx.beginPath(); ctx.arc(-8, -4, 8, 0, Math.PI * 2); ctx.arc(5, -7, 9, 0, Math.PI * 2); ctx.arc(0, 1, 7, 0, Math.PI * 2); ctx.fill();
    ctx.fillStyle = '#517b4b';
    ctx.beginPath(); ctx.arc(-4, -8, 5, 0, Math.PI * 2); ctx.fill();
    ctx.fillStyle = '#c45f52';
    for (let i = 0; i < 5; i++) {
      ctx.beginPath();
      ctx.arc(-8 + i * 4, -8 + Math.sin(i * 2) * 5, 2, 0, Math.PI * 2);
      ctx.fill();
    }
  } else if (n.type === 'rock') {
    drawShadow(0, 3, 15, 5);
    const scale = depleted ? 0.6 : 1;
    ctx.scale(scale, scale);
    ctx.fillStyle = '#6f746d';
    ctx.beginPath();
    ctx.moveTo(-14, 2); ctx.lineTo(-9, -10); ctx.lineTo(3, -15); ctx.lineTo(14, -5); ctx.lineTo(11, 4); ctx.lineTo(-5, 6);
    ctx.closePath(); ctx.fill();
    ctx.fillStyle = '#91968a';
    ctx.beginPath(); ctx.moveTo(-9, -10); ctx.lineTo(3, -15); ctx.lineTo(7, -7); ctx.lineTo(-3, -4); ctx.closePath(); ctx.fill();
    ctx.strokeStyle = 'rgba(45,50,46,.45)';
    ctx.beginPath(); ctx.moveTo(4, -3); ctx.lineTo(1, 5); ctx.moveTo(-4, -3); ctx.lineTo(-9, 2); ctx.stroke();
  } else if (n.type === 'driftwood') {
    drawShadow(0, 2, 15, 4);
    ctx.strokeStyle = '#7b5c3e'; ctx.lineWidth = 5;
    ctx.beginPath(); ctx.moveTo(-14, 1); ctx.lineTo(12, -5); ctx.stroke();
    ctx.strokeStyle = '#a17a50'; ctx.lineWidth = 2;
    ctx.beginPath(); ctx.moveTo(-13, -3); ctx.lineTo(10, -9); ctx.stroke();
    ctx.strokeStyle = '#63492f'; ctx.lineWidth = 3;
    ctx.beginPath(); ctx.moveTo(-5, 5); ctx.lineTo(8, 5); ctx.stroke();
  } else if (n.type === 'herb') {
    if (depleted) {
      ctx.strokeStyle = '#5b6e44'; ctx.lineWidth = 1.4;
      ctx.beginPath(); ctx.moveTo(-4, 1); ctx.lineTo(-2, -5); ctx.moveTo(3, 1); ctx.lineTo(4, -4); ctx.stroke();
      ctx.restore(); return;
    }
    ctx.strokeStyle = '#507b4b'; ctx.lineWidth = 1.5;
    for (let i = 0; i < 4; i++) {
      const ox = -5 + i * 3.5;
      ctx.beginPath(); ctx.moveTo(ox, 2); ctx.quadraticCurveTo(ox + (i % 2 ? 4 : -4), -8, ox + (i % 2 ? 1 : -1), -16); ctx.stroke();
      ctx.fillStyle = i % 2 ? '#6e9a5c' : '#7fa962';
      ctx.beginPath(); ctx.ellipse(ox + (i % 2 ? -3 : 3), -8, 3, 1.6, i, 0, Math.PI * 2); ctx.fill();
    }
    ctx.fillStyle = '#d7c270';
    ctx.beginPath(); ctx.arc(1, -17, 2.2, 0, Math.PI * 2); ctx.fill();
  }
  ctx.restore();
  if (depleted && n.regrowAt) {
    ctx.save();
    ctx.globalAlpha = 0.6;
    ctx.fillStyle = 'rgba(235,221,184,.5)';
    ctx.font = '8px "Microsoft YaHei",sans-serif';
    ctx.textAlign = 'center';
    ctx.fillText('恢复中', x, y - 18);
    ctx.restore();
  }
}

function drawStump(color) {
  ctx.fillStyle = color;
  ctx.fillRect(-5, -8, 10, 9);
  ctx.fillStyle = '#b09161';
  ctx.beginPath(); ctx.ellipse(0, -8, 5, 2.2, 0, 0, Math.PI * 2); ctx.fill();
  ctx.strokeStyle = '#7a5e3d'; ctx.lineWidth = 1;
  ctx.beginPath(); ctx.ellipse(0, -8, 2.5, 1.2, 0, 0, Math.PI * 2); ctx.stroke();
}

function drawShadow(x, y, rx, ry, alpha = 0.24) {
  ctx.fillStyle = `rgba(11,25,20,${alpha})`;
  ctx.beginPath(); ctx.ellipse(x, y, rx, ry, 0, 0, Math.PI * 2); ctx.fill();
}

function drawFire(f, big = false) {
  const x = f.x, y = f.y;
  const lit = f.fuel > 0;
  drawShadow(0, 3, 18, 6);
  ctx.save();
  ctx.translate(x, y);
  ctx.fillStyle = '#5d5e52';
  for (let i = 0; i < 7; i++) {
    const a = i / 7 * Math.PI * 2;
    ctx.beginPath(); ctx.ellipse(Math.cos(a) * 15, Math.sin(a) * 8 + 1, 4, 3, a, 0, Math.PI * 2); ctx.fill();
  }
  ctx.strokeStyle = '#5b402b'; ctx.lineWidth = 4;
  ctx.beginPath(); ctx.moveTo(-9, 1); ctx.lineTo(9, -3); ctx.moveTo(-7, -4); ctx.lineTo(8, 2); ctx.stroke();
  if (lit) {
    const flick = Math.sin(tNow * 12 + x) * 2;
    const h = big ? 37 : 23;
    ctx.fillStyle = 'rgba(220,110,49,.95)';
    ctx.beginPath();
    ctx.moveTo(-8, 0);
    ctx.quadraticCurveTo(-4, -h * 0.35, -2 + flick, -h);
    ctx.quadraticCurveTo(6, -h * 0.42, 8, 0);
    ctx.closePath(); ctx.fill();
    ctx.fillStyle = '#f0b761';
    ctx.beginPath();
    ctx.moveTo(-4, -1);
    ctx.quadraticCurveTo(-1, -h * 0.32, 1 + flick * 0.5, -h * 0.7);
    ctx.quadraticCurveTo(5, -h * 0.3, 5, 0);
    ctx.closePath(); ctx.fill();
    ctx.fillStyle = '#ffe0a0';
    ctx.beginPath(); ctx.ellipse(1, -4, 3, 5 + flick * 0.2, 0, 0, Math.PI * 2); ctx.fill();
    // 烟
    ctx.globalAlpha = 0.13;
    ctx.fillStyle = '#dce2d2';
    for (let i = 0; i < 3; i++) {
      const sy = -h - 10 - i * 12 - (tNow * 7 + i * 8) % 12;
      ctx.beginPath(); ctx.arc(Math.sin(tNow + i) * 6, sy, 6 + i * 3, 0, Math.PI * 2); ctx.fill();
    }
    ctx.globalAlpha = 1;
  }
  ctx.restore();
}

function drawShelter(sh) {
  ctx.save();
  ctx.translate(sh.x, sh.y);
  drawShadow(0, 3, 29, 8);
  ctx.strokeStyle = '#6b4e34'; ctx.lineWidth = 4;
  ctx.beginPath(); ctx.moveTo(-20, 2); ctx.lineTo(-16, -33); ctx.moveTo(18, 2); ctx.lineTo(15, -25); ctx.stroke();
  ctx.fillStyle = '#4f7040';
  ctx.beginPath();
  ctx.moveTo(-25, -12); ctx.lineTo(-18, -42); ctx.lineTo(21, -31); ctx.lineTo(24, -8); ctx.closePath(); ctx.fill();
  ctx.fillStyle = '#658450';
  for (let i = 0; i < 4; i++) {
    ctx.beginPath();
    ctx.ellipse(-12 + i * 10, -24 - i * 2, 8, 2.4, 0.25 + i * 0.1, 0, Math.PI * 2);
    ctx.fill();
  }
  ctx.strokeStyle = '#b49b6d'; ctx.lineWidth = 1;
  ctx.beginPath(); ctx.moveTo(-18, -42); ctx.lineTo(21, -31); ctx.stroke();
  ctx.fillStyle = 'rgba(20,35,24,.22)';
  ctx.beginPath(); ctx.ellipse(0, -5, 14, 7, 0, 0, Math.PI * 2); ctx.fill();
  ctx.restore();
}

function drawStorySites() {
  for (const site of storySites) {
    if (site.x < camera.x - 120 || site.x > camera.x + VW + 120 || site.y < camera.y - 140 || site.y > camera.y + VH + 120) continue;
    const x = site.x, y = site.y;
    const pulse = 0.5 + 0.5 * Math.sin(tNow * 2.2 + (site.id === 'cave' ? 1.7 : 0));
    ctx.save();
    ctx.translate(x, y);
    drawShadow(0, 8, 28, 9, 0.28);
    if (site.kind === 'camp') {
      ctx.fillStyle = '#6d5738';
      ctx.beginPath(); ctx.moveTo(-26, 6); ctx.lineTo(0, -30); ctx.lineTo(26, 6); ctx.closePath(); ctx.fill();
      ctx.fillStyle = '#3d3325';
      ctx.beginPath(); ctx.moveTo(-10, 6); ctx.lineTo(0, -19); ctx.lineTo(11, 6); ctx.closePath(); ctx.fill();
      ctx.strokeStyle = '#8d744d'; ctx.lineWidth = 2;
      ctx.beginPath(); ctx.moveTo(0, -30); ctx.lineTo(0, -40); ctx.stroke();
      ctx.fillStyle = '#4d4637'; ctx.fillRect(16, -1, 12, 9);
      ctx.fillStyle = '#2f5a58'; ctx.fillRect(18, -14, 12, 8);
      ctx.fillStyle = '#a98a5a'; ctx.fillRect(19, -13, 3, 3);
    } else if (site.kind === 'cave') {
      ctx.fillStyle = '#596055';
      ctx.beginPath(); ctx.ellipse(0, 0, 27, 20, 0, 0, Math.PI * 2); ctx.fill();
      ctx.fillStyle = '#2b3734';
      ctx.beginPath(); ctx.ellipse(0, 2, 14, 15, 0, 0, Math.PI * 2); ctx.fill();
      ctx.fillStyle = '#6b7062';
      ctx.beginPath(); ctx.ellipse(-20, -8, 9, 7, -0.4, 0, Math.PI * 2); ctx.fill();
      ctx.beginPath(); ctx.ellipse(19, -7, 8, 6, 0.5, 0, Math.PI * 2); ctx.fill();
      ctx.fillStyle = '#3a4f45'; ctx.fillRect(-8, 7, 14, 7);
    } else if (site.kind === 'fuel') {
      ctx.fillStyle = '#5b4b3d';
      ctx.beginPath(); ctx.moveTo(-34, 2); ctx.lineTo(-25, -24); ctx.lineTo(24, -18); ctx.lineTo(34, 5); ctx.closePath(); ctx.fill();
      ctx.fillStyle = '#775842';
      ctx.beginPath(); ctx.moveTo(-24, -23); ctx.lineTo(21, -17); ctx.lineTo(14, -6); ctx.lineTo(-18, -8); ctx.closePath(); ctx.fill();
      ctx.strokeStyle = '#b46b45'; ctx.lineWidth = 2;
      ctx.beginPath(); ctx.moveTo(-18, -8); ctx.lineTo(15, -6); ctx.moveTo(-10, -22); ctx.lineTo(5, 4); ctx.stroke();
      ctx.fillStyle = '#3e5c63';
      ctx.beginPath(); ctx.ellipse(20, 1, 8, 12, 0, 0, Math.PI * 2); ctx.fill();
      ctx.fillStyle = '#d0a25c';
      ctx.beginPath(); ctx.ellipse(20, -8, 7, 4, 0, 0, Math.PI * 2); ctx.fill();
      ctx.fillStyle = '#a34f37'; ctx.fillRect(-21, -3, 9, 14);
      ctx.fillStyle = '#d7c07e'; ctx.font = 'bold 7px Georgia,serif'; ctx.textAlign = 'center';
      ctx.fillText('1987', -16.5, 6);
      ctx.fillStyle = 'rgba(20,28,28,.5)';
      ctx.beginPath(); ctx.arc(28, -20, 8, 0, Math.PI * 2); ctx.fill();
    } else if (site.kind === 'spark') {
      ctx.fillStyle = '#4a4a44';
      ctx.fillRect(-25, -22, 46, 28);
      ctx.fillStyle = '#69665a';
      ctx.beginPath(); ctx.moveTo(-28, -22); ctx.lineTo(-14, -32); ctx.lineTo(25, -26); ctx.lineTo(19, -20); ctx.closePath(); ctx.fill();
      ctx.fillStyle = '#2b2c28'; ctx.fillRect(-8, -12, 18, 18);
      ctx.fillStyle = '#9b7b4b'; ctx.fillRect(-24, 1, 43, 5);
      ctx.strokeStyle = '#c9a15e'; ctx.lineWidth = 1.5;
      ctx.beginPath(); ctx.moveTo(24, -26); ctx.lineTo(24, -43); ctx.stroke();
      ctx.fillStyle = (0.6 + 0.4 * Math.sin(tNow * 3)) > 0.75 ? '#ffcf6a' : '#985338';
      ctx.beginPath(); ctx.arc(24, -44, 2.4, 0, Math.PI * 2); ctx.fill();
      ctx.fillStyle = 'rgba(255,154,74,.16)';
      ctx.beginPath(); ctx.ellipse(24, -44, 10, 10, 0, 0, Math.PI * 2); ctx.fill();
      ctx.fillStyle = '#2c2923';
      ctx.beginPath(); ctx.ellipse(-26, 7, 8, 3, 0.2, 0, Math.PI * 2); ctx.fill();
    }
    if (!site.found) {
      ctx.strokeStyle = `rgba(228,163,83,${0.22 + pulse * 0.3})`;
      ctx.lineWidth = 1.4;
      ctx.beginPath(); ctx.ellipse(0, 4, 42 + pulse * 4, 26 + pulse * 3, 0, 0, Math.PI * 2); ctx.stroke();
      ctx.fillStyle = `rgba(242,196,120,${0.8 + pulse * 0.2})`;
      ctx.font = 'bold 13px Georgia,serif'; ctx.textAlign = 'center';
      ctx.fillText('!', 0, -48 - pulse * 3);
    }
    ctx.fillStyle = site.found ? 'rgba(158,170,153,.55)' : 'rgba(242,224,182,.82)';
    ctx.font = '8px "Microsoft YaHei",sans-serif'; ctx.textAlign = 'center';
    ctx.fillText(site.name, 0, 28);
    ctx.restore();
  }
}

function drawSavage(e, aggro) {
  const hit = e.hitFlash > 0;
  ctx.save();
  ctx.scale(e.scale || 1, e.scale || 1);
  const swing = Math.sin(tNow * 7 + e.x * 0.1);
  drawShadow(0, 8, 16, 6, 0.3);
  ctx.strokeStyle = '#2c251f'; ctx.lineWidth = 4; ctx.lineCap = 'round';
  ctx.beginPath();
  ctx.moveTo(-4, 2); ctx.lineTo(-7 + swing * 2, 10);
  ctx.moveTo(4, 2); ctx.lineTo(7 - swing * 2, 10);
  ctx.stroke();
  ctx.fillStyle = hit ? '#d8c3a8' : '#4a3b2d';
  ctx.beginPath(); ctx.ellipse(0, -8, 8, 11, 0, 0, Math.PI * 2); ctx.fill();
  ctx.fillStyle = hit ? '#e8d6bc' : '#3b2f24';
  ctx.beginPath(); ctx.arc(0, -22, 6.5, 0, Math.PI * 2); ctx.fill();
  ctx.fillStyle = '#b5443a';
  ctx.beginPath(); ctx.moveTo(-6.5, -25); ctx.lineTo(-2, -32); ctx.lineTo(1, -25); ctx.closePath(); ctx.fill();
  ctx.fillStyle = isNight() || aggro ? '#e8a05a' : '#151210';
  ctx.beginPath(); ctx.arc(-2, -22, 1.3, 0, Math.PI * 2); ctx.arc(2.4, -22, 1.3, 0, Math.PI * 2); ctx.fill();
  ctx.strokeStyle = '#6b5a45'; ctx.lineWidth = 2.4;
  if (e.type === 'thrower') {
    ctx.beginPath(); ctx.moveTo(6, -14); ctx.lineTo(18, -40); ctx.stroke();
    ctx.fillStyle = '#c3c9bd';
    ctx.beginPath(); ctx.moveTo(18, -40); ctx.lineTo(22, -46); ctx.lineTo(16, -45); ctx.closePath(); ctx.fill();
  } else {
    ctx.beginPath(); ctx.moveTo(8, -12); ctx.lineTo(20, -20 + swing * 3); ctx.stroke();
  }
  if (e.type === 'elite') {
    ctx.strokeStyle = 'rgba(190,60,45,.85)'; ctx.lineWidth = 2;
    ctx.beginPath(); ctx.arc(0, -10, 13, 0.2, 2.6); ctx.stroke();
  }
  if (aggro) {
    ctx.fillStyle = '#e08970'; ctx.font = 'bold 12px Georgia,serif'; ctx.textAlign = 'center';
    ctx.fillText('!', 0, -40);
  }
  ctx.restore();
}

function drawEnemy(e) {
  if (e.dead) return;
  if (e.x < camera.x - 100 || e.x > camera.x + VW + 100 || e.y < camera.y - 120 || e.y > camera.y + VH + 100) return;
  const x = e.x, y = e.y;
  const aggro = dist(state.player.x, state.player.y, e.x, e.y) < e.aggro;
  const hit = e.hitFlash > 0;
  ctx.save();
  ctx.translate(x, y);
  if (e.type === 'boar') {
    const gait = Math.sin(tNow * (aggro ? 11 : 4.5) + e.x * 0.08);
    drawShadow(0, 9, 26 + Math.abs(gait) * 1.5, 9, 0.3);
    ctx.strokeStyle = '#3d3027'; ctx.lineWidth = 4; ctx.lineCap = 'round';
    [[-13, 6], [-5, 7], [7, 6], [14, 5]].forEach(([lx, ly], i) => {
      const stride = gait * (i % 2 ? 2.4 : -2.4);
      ctx.beginPath(); ctx.moveTo(lx, ly); ctx.lineTo(lx + (lx < 0 ? -2 : 2) + stride, ly + 9); ctx.stroke();
    });
    ctx.fillStyle = hit ? '#efdbc2' : '#584333';
    ctx.beginPath(); ctx.ellipse(-3, -3, 22, 13 + Math.sin(tNow * 2 + e.x) * 0.5, 0, 0, Math.PI * 2); ctx.fill();
    ctx.fillStyle = hit ? '#f2e2ca' : '#6a5140';
    ctx.beginPath(); ctx.ellipse(18, -7, 11, 9, 0.15, 0, Math.PI * 2); ctx.fill();
    // 鬃毛
    ctx.strokeStyle = 'rgba(39,31,25,.55)'; ctx.lineWidth = 1.2;
    for (let i = 0; i < 5; i++) {
      ctx.beginPath(); ctx.moveTo(-16 + i * 6, -13); ctx.lineTo(-18 + i * 6, -17); ctx.stroke();
    }
    ctx.fillStyle = '#96745b';
    ctx.beginPath(); ctx.ellipse(27, -4, 6, 4, 0.15, 0, Math.PI * 2); ctx.fill();
    ctx.fillStyle = '#4a3528';
    ctx.beginPath(); ctx.arc(29, -4, 1, 0, Math.PI * 2); ctx.arc(26, -3, 1, 0, Math.PI * 2); ctx.fill();
    ctx.fillStyle = '#e8e0c8';
    ctx.beginPath(); ctx.moveTo(24, 0); ctx.quadraticCurveTo(30, 5, 31, 7); ctx.quadraticCurveTo(28, 4, 26, 1); ctx.closePath(); ctx.fill();
    ctx.fillStyle = aggro || isNight() ? '#f0b96a' : '#211d19';
    ctx.beginPath(); ctx.arc(18, -11, 1.8, 0, Math.PI * 2); ctx.fill();
    if (aggro || isNight()) {
      ctx.fillStyle = 'rgba(240,185,106,.15)';
      ctx.beginPath(); ctx.arc(18, -11, 5, 0, Math.PI * 2); ctx.fill();
    }
    ctx.fillStyle = '#3a2b21';
    ctx.beginPath(); ctx.moveTo(-12, -13); ctx.lineTo(-7, -23); ctx.lineTo(-2, -13); ctx.closePath(); ctx.fill();
    ctx.fillStyle = 'rgba(150,116,90,.35)';
    ctx.beginPath(); ctx.ellipse(-10, -7, 8, 3, -0.25, 0, Math.PI * 2); ctx.fill();
    if (aggro) {
      ctx.fillStyle = '#e08970'; ctx.font = 'bold 12px Georgia,serif'; ctx.textAlign = 'center';
      ctx.fillText('!', 0, -34);
    }
  } else if (e.type === 'snake') {
    const slither = Math.sin(tNow * 8 + e.y * 0.06);
    drawShadow(0, 6, 18, 5, 0.25);
    ctx.strokeStyle = hit ? '#e8dcc6' : '#596d3e'; ctx.lineWidth = 5; ctx.lineCap = 'round';
    ctx.beginPath();
    ctx.moveTo(-18, 8);
    ctx.quadraticCurveTo(-8, -6 + slither * 2, 1, 3);
    ctx.quadraticCurveTo(9, 11 + slither * 2, 15, 0);
    ctx.stroke();
    ctx.strokeStyle = 'rgba(196,208,128,.24)'; ctx.lineWidth = 1;
    ctx.beginPath();
    ctx.moveTo(-14, 6); ctx.quadraticCurveTo(-6, -2, 0, 3);
    ctx.quadraticCurveTo(8, 8, 13, 1);
    ctx.stroke();
    ctx.fillStyle = hit ? '#f0e4ce' : '#6f8248';
    ctx.beginPath(); ctx.ellipse(16, -2, 6, 4, -0.4, 0, Math.PI * 2); ctx.fill();
    ctx.strokeStyle = '#d9866b'; ctx.lineWidth = 1.5;
    ctx.beginPath(); ctx.moveTo(21, -2); ctx.lineTo(27, -5 + slither); ctx.moveTo(21, -1); ctx.lineTo(27, 1 + slither); ctx.stroke();
    ctx.fillStyle = isNight() || aggro ? '#f0c06b' : '#201b15';
    ctx.beginPath(); ctx.arc(17.5, -3.5, 1.1, 0, Math.PI * 2); ctx.fill();
    if (aggro) {
      ctx.fillStyle = '#e08970'; ctx.font = 'bold 11px Georgia,serif'; ctx.textAlign = 'center';
      ctx.fillText('!', 6, -20);
    }
  } else {
    drawSavage(e, aggro);
  }
  if (e.hp < e.maxHp || aggro) {
    const w = 34;
    ctx.fillStyle = 'rgba(0,0,0,.55)'; ctx.fillRect(-w / 2, -24, w, 3);
    ctx.fillStyle = '#c86b55'; ctx.fillRect(-w / 2, -24, w * (e.hp / e.maxHp), 3);
  }
  if (aggro) {
    ctx.fillStyle = 'rgba(240,215,176,.85)';
    ctx.font = '8px "Microsoft YaHei",sans-serif'; ctx.textAlign = 'center';
    ctx.fillText(e.name, 0, 22);
  }
  ctx.restore();
}

function drawRocks() {
  rocks.forEach(rk => {
    const k = rk.t > 0 ? 1 - rk.t / 2 : 1;
    ctx.save();
    ctx.strokeStyle = `rgba(226,84,58,${0.4 + 0.45 * Math.abs(Math.sin(tNow * 9))})`;
    ctx.lineWidth = 3;
    ctx.beginPath(); ctx.arc(rk.x, rk.y, rk.r, 0, Math.PI * 2); ctx.stroke();
    if (rk.t > 0) {
      ctx.fillStyle = `rgba(226,84,58,${0.08 + k * 0.2})`;
      ctx.beginPath(); ctx.arc(rk.x, rk.y, Math.max(1, rk.r * k), 0, Math.PI * 2); ctx.fill();
    } else {
      ctx.fillStyle = 'rgba(58,48,42,.62)';
      ctx.beginPath(); ctx.arc(rk.x, rk.y, rk.r * 0.72, 0, Math.PI * 2); ctx.fill();
    }
    ctx.restore();
  });
}

function inCargoHold() {
  if ((ISLANDS[state.currentIsland] || ISLANDS[0]).key !== 'cove') return false;
  const site = storySites.find(s => s.id === 'fuel');
  if (!site) return false;
  return Math.abs(state.player.x - site.x) < 150 && Math.abs(state.player.y - site.y) < 130;
}

function drawPart(part) {
  const pulse = 0.5 + Math.sin(tNow * 4) * 0.5;
  ctx.save();
  ctx.translate(part.x, part.y);
  ctx.shadowColor = 'rgba(240,205,120,' + (0.5 + pulse * 0.5) + ')';
  ctx.shadowBlur = 14 + pulse * 12;
  ctx.fillStyle = '#d8c48a';
  ctx.beginPath();
  ctx.moveTo(0, -12); ctx.lineTo(10, 0); ctx.lineTo(0, 12); ctx.lineTo(-10, 0);
  ctx.closePath(); ctx.fill();
  ctx.restore();
}

function drawCaveEntrance() {
  const e = caveEntrance;
  const pulse = 0.5 + Math.sin(tNow * 1.6) * 0.5;
  ctx.save();
  ctx.translate(e.x, e.y);
  // 蓝色微光
  const glow = ctx.createRadialGradient(0, 0, 6, 0, 0, 90);
  glow.addColorStop(0, 'rgba(150,220,240,' + (0.16 + pulse * 0.1) + ')');
  glow.addColorStop(1, 'rgba(120,190,220,0)');
  ctx.fillStyle = glow;
  ctx.beginPath(); ctx.arc(0, 0, 90, 0, Math.PI * 2); ctx.fill();
  // 霜圈
  ctx.strokeStyle = 'rgba(210,240,250,.28)';
  ctx.lineWidth = 2;
  ctx.beginPath(); ctx.ellipse(0, 6, 34, 14, 0, 0, Math.PI * 2); ctx.stroke();
  // 黑色裂隙
  ctx.fillStyle = '#05080a';
  ctx.beginPath();
  ctx.moveTo(-22, 10);
  ctx.lineTo(-14, -12); ctx.lineTo(-6, -22); ctx.lineTo(2, -10);
  ctx.lineTo(10, -18); ctx.lineTo(16, 2); ctx.lineTo(22, 10);
  ctx.quadraticCurveTo(0, 18, -22, 10);
  ctx.closePath(); ctx.fill();
  // 冰晶
  ctx.fillStyle = 'rgba(150,220,245,.75)';
  [[-26, -6, -0.4], [-19, 4, -0.2], [18, -4, 0.3]].forEach(([x, y, r]) => {
    ctx.save(); ctx.translate(x, y); ctx.rotate(r);
    ctx.beginPath(); ctx.moveTo(0, -10); ctx.lineTo(3, 0); ctx.lineTo(0, 8); ctx.lineTo(-3, 0); ctx.closePath(); ctx.fill();
    ctx.restore();
  });
  ctx.restore();
  ctx.fillStyle = 'rgba(200,235,245,.7)';
  ctx.font = '9px "Microsoft YaHei",sans-serif';
  ctx.textAlign = 'center';
  ctx.fillText('冰洞', e.x, e.y - 32);
}

function inCaveDarkness() {
  const ps = worldToScreen(state.player.x, state.player.y);
  const alt = state.tools.torch ? 200 : 78;
  const g = ctx.createRadialGradient(ps.x, ps.y, alt * 0.16, ps.x, ps.y, alt);
  g.addColorStop(0, 'rgba(4,10,16,.30)');
  g.addColorStop(0.6, 'rgba(4,10,16,.90)');
  g.addColorStop(1, 'rgba(2,6,10,.99)');
  ctx.fillStyle = g;
  ctx.fillRect(0, 0, VW, VH);
  ctx.fillStyle = 'rgba(90,150,180,.06)';
  ctx.fillRect(0, 0, VW, VH);
}

function drawLore(l) {
  const pulse = 0.55 + Math.sin(tNow * 3 + l.x) * 0.25;
  ctx.save();
  ctx.translate(l.x, l.y);
  ctx.shadowColor = 'rgba(240,220,150,' + pulse + ')';
  ctx.shadowBlur = 10 + pulse * 8;
  ctx.fillStyle = '#e8dcb8';
  ctx.fillRect(-7, -9, 14, 18);
  ctx.strokeStyle = 'rgba(120,95,60,.7)';
  ctx.lineWidth = 1;
  ctx.beginPath(); ctx.moveTo(-4, -4); ctx.lineTo(4, -4); ctx.moveTo(-4, 0); ctx.lineTo(4, 0); ctx.moveTo(-4, 4); ctx.lineTo(2, 4); ctx.stroke();
  ctx.restore();
}

function drawWall(w) {
  const ratio = Math.max(0, w.hp / w.maxHp);
  ctx.save();
  ctx.translate(w.x, w.y);
  drawShadow(0, 4, 18, 6, 0.22);
  ctx.rotate(w.rot || 0);
  ctx.strokeStyle = '#6b4b2f';
  ctx.lineWidth = 3;
  for (let i = -12; i <= 12; i += 8) {
    ctx.beginPath(); ctx.moveTo(i, -10); ctx.lineTo(i, 10); ctx.stroke();
  }
  ctx.strokeStyle = '#8a6238';
  ctx.lineWidth = 2;
  ctx.beginPath(); ctx.moveTo(-14, -6); ctx.lineTo(14, -6); ctx.moveTo(-14, 6); ctx.lineTo(14, 6); ctx.stroke();
  if (ratio < 0.6) {
    ctx.strokeStyle = 'rgba(200,80,60,' + (1 - ratio) + ')';
    ctx.lineWidth = 1.5;
    ctx.beginPath(); ctx.moveTo(-6, -10); ctx.lineTo(2, 4); ctx.lineTo(-3, 9); ctx.stroke();
  }
  ctx.restore();
}

function drawTrap(tr) {
  ctx.save();
  ctx.translate(tr.x, tr.y);
  ctx.fillStyle = 'rgba(20,14,10,.55)';
  ctx.beginPath(); ctx.ellipse(0, 2, 16, 9, 0, 0, Math.PI * 2); ctx.fill();
  ctx.strokeStyle = '#8a6238';
  ctx.lineWidth = 2;
  for (let i = 0; i < 5; i++) {
    const a = -1.1 + i * 0.55;
    ctx.beginPath(); ctx.moveTo(Math.cos(a) * 14, Math.sin(a) * 8);
    ctx.lineTo(Math.cos(a) * 6, Math.sin(a) * 4 - 7); ctx.stroke();
  }
  ctx.restore();
}

function drawBoat() {
  const pulse = 0.5 + Math.sin(tNow * 5) * 0.5;
  ctx.save();
  ctx.translate(boat.x, boat.y);
  ctx.shadowColor = 'rgba(245,225,150,.95)';
  ctx.shadowBlur = 14 + pulse * 16;
  ctx.fillStyle = '#c9c3ad';
  ctx.beginPath();
  ctx.moveTo(-30, -8); ctx.quadraticCurveTo(0, 16, 30, -8);
  ctx.quadraticCurveTo(0, -2, -30, -8);
  ctx.closePath(); ctx.fill();
  ctx.fillStyle = '#8e6b45';
  ctx.fillRect(-4, -20, 8, 14);
  ctx.fillStyle = '#f0dca0';
  ctx.beginPath(); ctx.arc(0, -24, 3.4 + pulse * 1.4, 0, Math.PI * 2); ctx.fill();
  ctx.restore();
  ctx.fillStyle = 'rgba(248,232,180,' + (0.6 + pulse * 0.4) + ')';
  ctx.font = 'bold 9px "Microsoft YaHei",sans-serif';
  ctx.textAlign = 'center';
  ctx.fillText('救援小艇', boat.x, boat.y - 34);
}

function drawDock() {
  if (!dock) return;
  if (dock.x < camera.x - 100 || dock.x > camera.x + VW + 100 || dock.y < camera.y - 120 || dock.y > camera.y + VH + 100) return;
  const x = dock.x, y = dock.y;
  ctx.save();
  ctx.translate(x, y);
  drawShadow(0, 8, 30, 9, 0.25);
  ctx.fillStyle = '#6f5538';
  for (let i = 0; i < 4; i++) {
    ctx.beginPath(); ctx.ellipse(0, i * 4 - 3, 25 - i * 2, 4, 0, 0, Math.PI * 2); ctx.fill();
  }
  ctx.strokeStyle = '#8d7048'; ctx.lineWidth = 3;
  ctx.beginPath(); ctx.moveTo(0, -3); ctx.lineTo(0, -44); ctx.stroke();
  ctx.fillStyle = state.story.blackbox ? '#c9b47e' : '#6f6a58';
  ctx.beginPath(); ctx.moveTo(1, -40); ctx.lineTo(18, -34); ctx.lineTo(1, -27); ctx.closePath(); ctx.fill();
  ctx.fillStyle = 'rgba(242,224,182,.82)';
  ctx.font = '8px "Microsoft YaHei",sans-serif'; ctx.textAlign = 'center';
  ctx.fillText(state.story.blackbox ? '木筏 · 出海' : '木筏', 0, 26);
  ctx.restore();
}

function drawWreck() {
  if (!wreck) return;
  const x = wreck.x, y = wreck.y;
  ctx.save();
  ctx.translate(x, y);
  ctx.rotate(-0.18);
  drawShadow(0, 7, 38, 10, 0.3);
  ctx.fillStyle = '#c6c8bd';
  ctx.beginPath();
  ctx.moveTo(-36, -6); ctx.lineTo(-14, -17); ctx.lineTo(36, -10); ctx.lineTo(28, 9); ctx.lineTo(-26, 8); ctx.closePath(); ctx.fill();
  ctx.fillStyle = '#9b9e94';
  ctx.beginPath(); ctx.moveTo(-26, 8); ctx.lineTo(28, 9); ctx.lineTo(22, 14); ctx.lineTo(-21, 13); ctx.closePath(); ctx.fill();
  ctx.fillStyle = '#a64f3b';
  ctx.fillRect(-31, -2, 58, 3);
  ctx.fillStyle = '#5f7377';
  for (let i = 0; i < 3; i++) {
    ctx.beginPath(); ctx.ellipse(-20 + i * 14, -8, 5, 3, 0, 0, Math.PI * 2); ctx.fill();
  }
  ctx.strokeStyle = '#888d82'; ctx.lineWidth = 4;
  ctx.beginPath(); ctx.moveTo(10, 2); ctx.lineTo(42, 24); ctx.stroke();
  ctx.fillStyle = '#d9d9cf';
  ctx.beginPath(); ctx.moveTo(-20, -16); ctx.lineTo(-2, -23); ctx.lineTo(12, -15); ctx.closePath(); ctx.fill();
  ctx.fillStyle = '#7f4435';
  ctx.font = 'bold 8px monospace'; ctx.textAlign = 'center';
  ctx.fillText('SOS', 0, -3);
  ctx.restore();
  if (!wreck.looted) {
    ctx.fillStyle = 'rgba(242,224,182,.72)';
    ctx.font = '8px "Microsoft YaHei",sans-serif'; ctx.textAlign = 'center';
    ctx.fillText('飞机残骸', x, y + 26);
  }
}

function drawBeacon() {
  if (!beacon) return;
  const x = beacon.x, y = beacon.y;
  const lit = beacon.fuel > 0;
  ctx.save();
  ctx.translate(x, y);
  drawShadow(0, 5, 26, 8);
  ctx.fillStyle = '#5d5d50';
  for (let i = 0; i < 9; i++) {
    const a = i / 9 * Math.PI * 2;
    ctx.beginPath(); ctx.ellipse(Math.cos(a) * 24, Math.sin(a) * 12 + 2, 5, 3.5, a, 0, Math.PI * 2); ctx.fill();
  }
  ctx.strokeStyle = '#684d34'; ctx.lineWidth = 5;
  ctx.beginPath();
  ctx.moveTo(-16, 2); ctx.lineTo(-5, -45);
  ctx.moveTo(16, 2); ctx.lineTo(5, -45);
  ctx.moveTo(-13, 2); ctx.lineTo(13, -41);
  ctx.stroke();
  ctx.fillStyle = '#7c5c3c';
  ctx.fillRect(-8, -46, 16, 5);
  ctx.fillStyle = '#4b4d44';
  ctx.beginPath(); ctx.ellipse(0, -50, 15, 5, 0, 0, Math.PI * 2); ctx.fill();
  if (lit) {
    const flick = Math.sin(tNow * 11) * 3;
    ctx.fillStyle = '#d56835';
    ctx.beginPath();
    ctx.moveTo(-12, -50);
    ctx.quadraticCurveTo(-8, -78, 1 + flick, -101);
    ctx.quadraticCurveTo(9, -74, 12, -50);
    ctx.closePath(); ctx.fill();
    ctx.fillStyle = '#f1b65e';
    ctx.beginPath();
    ctx.moveTo(-6, -51);
    ctx.quadraticCurveTo(-2, -74, 2 + flick, -88);
    ctx.quadraticCurveTo(7, -68, 7, -51);
    ctx.closePath(); ctx.fill();
    ctx.globalAlpha = 0.12;
    ctx.fillStyle = '#e5e5d2';
    for (let i = 0; i < 4; i++) {
      ctx.beginPath(); ctx.arc(Math.sin(tNow + i) * 10, -108 - i * 16 - (tNow * 10 + i * 13) % 16, 9 + i * 4, 0, Math.PI * 2); ctx.fill();
    }
    ctx.globalAlpha = 1;
    ctx.fillStyle = '#d8d2bd';
    ctx.font = '8px "Microsoft YaHei",sans-serif'; ctx.textAlign = 'center';
    ctx.fillText('烽火台', 0, 26);
  }
  ctx.restore();
}

// 在玩家身上画出持有的工具；耐久低于 20% 时工具泛红并闪烁。
// 坐标与 drawPlayer 的身体同一个本地空间（角色是正面站立的精灵，不做朝向旋转）。
function drawHeldTools(p) {
  const swing = p.moving ? Math.sin(p.walk) : Math.sin(tNow * 1.7) * 0.35;
  const isLow = k => state.tools[k] && state.toolDur[k] <= state.toolMaxDur[k] * 0.2;
  const glow = k => {
    if (!isLow(k)) return;
    ctx.shadowColor = 'rgba(229,138,114,.95)';
    ctx.shadowBlur = 5 + Math.abs(Math.sin(tNow * 6)) * 4;
  };

  // 长矛：右手斜握在身侧
  if (state.tools.spear) {
    const low = isLow('spear');
    ctx.save();
    ctx.translate(10, -18);
    ctx.rotate(swing * 0.055);
    glow('spear');
    ctx.strokeStyle = low ? '#7e4134' : '#9b7a4e'; ctx.lineWidth = 2.3;
    ctx.beginPath(); ctx.moveTo(0, 0); ctx.lineTo(12, 22); ctx.stroke();
    ctx.fillStyle = low ? '#c96a55' : '#c7c9bd';
    ctx.beginPath(); ctx.moveTo(12, 22); ctx.lineTo(15, 27); ctx.lineTo(10, 25); ctx.closePath(); ctx.fill();
    ctx.restore();
  }

  // 火把：左手举火，照亮货舱
  if (state.tools.torch) {
    const flick = Math.sin(tNow * 13) * 0.9 + Math.sin(tNow * 7.3) * 0.6;
    ctx.save();
    ctx.translate(-9, -14);
    ctx.strokeStyle = '#7a5a38'; ctx.lineWidth = 2;
    ctx.beginPath(); ctx.moveTo(0, 0); ctx.lineTo(-4, -13); ctx.stroke();
    ctx.shadowColor = 'rgba(240,170,80,.9)';
    ctx.shadowBlur = 9 + Math.abs(flick) * 4;
    ctx.fillStyle = '#f0a552';
    ctx.beginPath(); ctx.ellipse(-4, -18 + flick * 0.4, 3.4, 5.6, 0, 0, Math.PI * 2); ctx.fill();
    ctx.fillStyle = '#ffe3a6';
    ctx.beginPath(); ctx.ellipse(-4, -17 + flick * 0.3, 1.6, 3.1, 0, 0, Math.PI * 2); ctx.fill();
    ctx.restore();
  }

  // 石斧：左手提着
  if (state.tools.axe) {
    const low = isLow('axe');
    ctx.save();
    ctx.translate(-10, -13);
    ctx.rotate(-swing * 0.06);
    glow('axe');
    ctx.strokeStyle = low ? '#7e4134' : '#9b7a4e'; ctx.lineWidth = 2;
    ctx.beginPath(); ctx.moveTo(0, 0); ctx.lineTo(-6, 11); ctx.stroke();
    ctx.fillStyle = low ? '#c96a55' : '#8f9388';
    ctx.beginPath(); ctx.moveTo(-6, 11); ctx.lineTo(-12, 8); ctx.lineTo(-10, 15); ctx.closePath(); ctx.fill();
    ctx.restore();
  }

  // 水囊：挂在左侧腰间，装着水时露出水珠
  if (state.tools.waterskin) {
    const low = isLow('waterskin');
    ctx.save();
    ctx.translate(-8, -4);
    glow('waterskin');
    ctx.fillStyle = low ? '#b95a47' : '#8e6b45';
    ctx.beginPath(); ctx.ellipse(0, 0, 4.6, 6.4, 0.18, 0, Math.PI * 2); ctx.fill();
    ctx.strokeStyle = low ? '#e5a08c' : '#c9a978'; ctx.lineWidth = 1;
    ctx.beginPath(); ctx.moveTo(-4.4, -4.4); ctx.lineTo(4.2, -3.2); ctx.stroke();
    ctx.fillStyle = '#5b402b'; ctx.fillRect(-1, -8, 2, 3);
    if ((state.inv.water || 0) > 0 || (state.inv.cleanWater || 0) > 0) {
      ctx.fillStyle = '#5fb3c4';
      ctx.beginPath(); ctx.arc(0, 1.2, 1.8, 0, Math.PI * 2); ctx.fill();
    }
    ctx.restore();
  }
}

function drawPlayer() {
  const p = state.player;
  const sit = state.resting;
  const bob = p.moving && !sit ? Math.sin(p.walk * 2) * 1.4 : 0;
  ctx.save();
  ctx.translate(p.x, p.y + bob);
  drawShadow(0, 5, 11, 5, 0.32);
  if (sit) {
    ctx.fillStyle = '#b55036';
    ctx.beginPath(); ctx.ellipse(0, -5, 9, 7, 0, 0, Math.PI * 2); ctx.fill();
    ctx.strokeStyle = '#332b24'; ctx.lineWidth = 4;
    ctx.beginPath(); ctx.moveTo(-4, -1); ctx.lineTo(-9, 5); ctx.moveTo(5, -1); ctx.lineTo(10, 5); ctx.stroke();
    ctx.fillStyle = '#d0a176';
    ctx.beginPath(); ctx.arc(0, -15, 6.5, 0, Math.PI * 2); ctx.fill();
    ctx.fillStyle = '#33251d';
    ctx.beginPath(); ctx.arc(0, -17, 6.3, Math.PI, Math.PI * 2); ctx.fill();
    ctx.restore();
    return;
  }
  const step = p.moving ? Math.sin(p.walk) * 3.5 : 0;
  const armSwing = p.moving ? Math.sin(p.walk) * 2.6 : Math.sin(tNow * 1.7) * 0.4;
  const breathe = Math.sin(tNow * 2.1 + p.walk * 0.2) * 0.35;
  ctx.strokeStyle = '#4b4337'; ctx.lineWidth = 4; ctx.lineCap = 'round';
  ctx.beginPath();
  ctx.moveTo(-3, -5); ctx.lineTo(-4 - step, 3);
  ctx.moveTo(3, -5); ctx.lineTo(4 + step, 3);
  ctx.stroke();
  ctx.fillStyle = '#2e332f';
  ctx.beginPath(); ctx.ellipse(-4 - step, 4, 4, 2, 0, 0, Math.PI * 2); ctx.ellipse(4 + step, 4, 4, 2, 0, 0, Math.PI * 2); ctx.fill();
  // 身体：暗部 + 高光
  ctx.fillStyle = '#a84430';
  ctx.beginPath(); ctx.ellipse(0, -12 + breathe, 8.5, 11.5, 0, 0, Math.PI * 2); ctx.fill();
  ctx.fillStyle = '#c05a3d';
  ctx.beginPath(); ctx.ellipse(-2.2, -13 + breathe, 5.2, 9.2, -0.08, 0, Math.PI * 2); ctx.fill();
  ctx.fillStyle = 'rgba(255,214,170,.13)';
  ctx.beginPath(); ctx.ellipse(-4, -15 + breathe, 2.2, 5.5, -0.2, 0, Math.PI * 2); ctx.fill();
  ctx.fillStyle = '#8f3f2c';
  ctx.beginPath(); ctx.ellipse(0, -7 + breathe, 7, 4, 0, 0, Math.PI * 2); ctx.fill();
  // 背包与肩带
  ctx.fillStyle = '#6d543a';
  ctx.beginPath(); ctx.ellipse(0, -13 + breathe, 6, 7, 0, 0, Math.PI * 2); ctx.fill();
  ctx.strokeStyle = '#4b3826'; ctx.lineWidth = 1.5;
  ctx.beginPath(); ctx.moveTo(-5, -15 + breathe); ctx.lineTo(5, -15 + breathe); ctx.stroke();
  ctx.strokeStyle = '#3e2f21'; ctx.lineWidth = 1.2;
  ctx.beginPath(); ctx.moveTo(-7, -16 + breathe); ctx.lineTo(-4, -8 + breathe); ctx.moveTo(7, -16 + breathe); ctx.lineTo(4, -8 + breathe); ctx.stroke();
  // 手臂随步伐摆动
  ctx.strokeStyle = '#d0a176'; ctx.lineWidth = 3.2;
  ctx.beginPath();
  ctx.moveTo(-7, -14 + breathe); ctx.lineTo(-10 - armSwing, -5);
  ctx.moveTo(7, -14 + breathe); ctx.lineTo(10 + armSwing, -6);
  ctx.stroke();
  // 头与发际
  ctx.fillStyle = '#d7a87c';
  ctx.beginPath(); ctx.arc(0, -24 + breathe * 0.5, 7.2, 0, Math.PI * 2); ctx.fill();
  ctx.fillStyle = 'rgba(105,63,43,.25)';
  ctx.beginPath(); ctx.arc(2, -22.5 + breathe * 0.5, 5.5, -0.6, 1.8); ctx.fill();
  ctx.fillStyle = '#34251c';
  ctx.beginPath(); ctx.arc(0, -26 + breathe * 0.5, 7.3, Math.PI, Math.PI * 2); ctx.fill();
  ctx.beginPath(); ctx.ellipse(-6.2, -23.5 + breathe * 0.5, 1.7, 4.1, 0.18, 0, Math.PI * 2); ctx.fill();
  ctx.beginPath(); ctx.ellipse(6.2, -23.5 + breathe * 0.5, 1.7, 4.1, -0.18, 0, Math.PI * 2); ctx.fill();
  ctx.fillStyle = 'rgba(215,168,124,.85)';
  ctx.beginPath(); ctx.ellipse(-7.3, -23 + breathe * 0.5, 1.2, 1.8, 0, 0, Math.PI * 2); ctx.fill();
  ctx.beginPath(); ctx.ellipse(7.3, -23 + breathe * 0.5, 1.2, 1.8, 0, 0, Math.PI * 2); ctx.fill();
  ctx.strokeStyle = 'rgba(91,51,37,.55)'; ctx.lineWidth = 0.8;
  ctx.beginPath(); ctx.moveTo(-1.8, -20.8 + breathe * 0.5); ctx.lineTo(1.8, -20.8 + breathe * 0.5); ctx.stroke();
  ctx.fillStyle = '#2c211a';
  ctx.beginPath(); ctx.arc(Math.cos(p.dir) * 3.8, -23 + breathe * 0.5 + Math.sin(p.dir) * 1.4, 1.1, 0, Math.PI * 2); ctx.fill();
  // 工具（斧头 / 长矛 / 水囊，含低耐久红光）
  drawHeldTools(p);
  ctx.restore();
}

/* --------------------------- 绘制：光照与天气 --------------------------- */

function worldToScreen(x, y) {
  return { x: x - camera.x, y: y - camera.y };
}

function drawNight() {
  const a = darkness();
  if (a <= 0.005) return;
  nctx.setTransform(DPR, 0, 0, DPR, 0, 0);
  nctx.clearRect(0, 0, VW, VH);
  nctx.fillStyle = `rgba(3,10,23,${a})`;
  nctx.fillRect(0, 0, VW, VH);
  nctx.globalCompositeOperation = 'destination-out';
  const hole = (x, y, r, strength) => {
    const g = nctx.createRadialGradient(x, y, r * 0.12, x, y, r);
    g.addColorStop(0, `rgba(0,0,0,${strength})`);
    g.addColorStop(0.55, `rgba(0,0,0,${strength * 0.55})`);
    g.addColorStop(1, 'rgba(0,0,0,0)');
    nctx.fillStyle = g;
    nctx.fillRect(x - r, y - r, r * 2, r * 2);
  };
  const ps = worldToScreen(state.player.x, state.player.y);
  const litNear = litFireNear(125) || state.tools.torch;
  hole(ps.x, ps.y, litNear ? 168 : 60, litNear ? 0.92 : 0.28);
  fires.forEach(f => {
    if (f.fuel <= 0) return;
    const s = worldToScreen(f.x, f.y);
    hole(s.x, s.y, 175, 0.55);
  });
  if (beacon && beacon.fuel > 0) {
    const s = worldToScreen(beacon.x, beacon.y);
    hole(s.x, s.y, 245, 0.7);
  }
  nctx.globalCompositeOperation = 'source-over';
  ctx.drawImage(nightCanvas, 0, 0, VW, VH);

  ctx.save();
  ctx.globalCompositeOperation = 'lighter';
  const glow = (x, y, r, alpha) => {
    const g = ctx.createRadialGradient(x, y, 0, x, y, r);
    g.addColorStop(0, `rgba(243,160,73,${alpha})`);
    g.addColorStop(0.4, `rgba(216,117,55,${alpha * 0.4})`);
    g.addColorStop(1, 'rgba(216,117,55,0)');
    ctx.fillStyle = g;
    ctx.fillRect(x - r, y - r, r * 2, r * 2);
  };
  fires.forEach(f => {
    if (f.fuel <= 0) return;
    const s = worldToScreen(f.x, f.y);
    glow(s.x, s.y, 150, 0.13);
  });
  if (beacon && beacon.fuel > 0) {
    const s = worldToScreen(beacon.x, beacon.y);
    glow(s.x, s.y, 220, 0.15);
  }
  ctx.restore();
}

function drawRain() {
  if (state.weather !== 'rain' && state.weather !== 'storm') return;
  const heavy = state.weather === 'storm';
  const count = heavy ? 145 : 75;
  ctx.save();
  ctx.strokeStyle = `rgba(183,216,222,${heavy ? 0.24 : 0.17})`;
  ctx.lineWidth = 1;
  ctx.beginPath();
  for (let i = 0; i < count; i++) {
    const speed = 580 + (i % 7) * 50;
    const x = ((hash2(i, 3) * (VW + 200) + tNow * 90) % (VW + 200)) - 100;
    const y = ((hash2(i, 9) * VH + tNow * speed) % (VH + 60)) - 30;
    ctx.moveTo(x, y);
    ctx.lineTo(x - (heavy ? 9 : 6), y + (heavy ? 22 : 16));
  }
  ctx.stroke();
  // 地面溅水
  ctx.strokeStyle = `rgba(205,232,232,${heavy ? 0.2 : 0.12})`;
  for (let i = 0; i < (heavy ? 18 : 10); i++) {
    const x = (hash2(i, 21) * VW + tNow * 14) % VW;
    const y = (hash2(i, 27) * VH + tNow * 22) % VH;
    ctx.beginPath();
    ctx.arc(x, y, 2 + (i % 3), Math.PI * 0.15, Math.PI * 0.85);
    ctx.stroke();
  }
  ctx.restore();
}

function drawFloats() {
  ctx.save();
  state.floats.forEach(f => {
    const s = worldToScreen(f.x, f.y);
    ctx.globalAlpha = clamp(f.life / f.max * 1.4, 0, 1);
    ctx.font = 'bold 11px "Microsoft YaHei",sans-serif';
    ctx.textAlign = 'center';
    ctx.lineWidth = 3;
    ctx.strokeStyle = 'rgba(4,12,12,.7)';
    ctx.strokeText(f.text, s.x, s.y);
    ctx.fillStyle = f.color;
    ctx.fillText(f.text, s.x, s.y);
  });
  ctx.restore();
}

let grainPattern = null;

function drawAtmosphere() {
  const profile = ISLANDS[state.currentIsland] || ISLANDS[0];
  const h = state.clock / 60;
  ctx.save();

  // 日出 / 日落暖光
  let warm = 0;
  if (h >= 5 && h < 8) warm = (1 - Math.abs(h - 6.4) / 1.6) * 0.13;
  else if (h >= 16.5 && h < 19.5) warm = (1 - Math.abs(h - 17.8) / 1.7) * 0.16;
  if (warm > 0.004) {
    const g = ctx.createLinearGradient(0, 0, VW * 0.4, VH);
    g.addColorStop(0, `rgba(255,184,102,${warm})`);
    g.addColorStop(0.55, `rgba(226,123,73,${warm * 0.45})`);
    g.addColorStop(1, 'rgba(91,70,86,0)');
    ctx.fillStyle = g;
    ctx.fillRect(0, 0, VW, VH);
  }

  // 白天斜射光
  if (h >= 8 && h < 17) {
    const light = ctx.createLinearGradient(0, 0, VW, VH);
    light.addColorStop(0, 'rgba(255,236,185,.055)');
    light.addColorStop(0.45, 'rgba(255,236,185,.012)');
    light.addColorStop(1, 'rgba(255,236,185,0)');
    ctx.fillStyle = light;
    ctx.fillRect(0, 0, VW, VH);
  }

  // 缓慢移动的云影
  ctx.globalAlpha = 0.055;
  for (let i = 0; i < 3; i++) {
    const cx = ((tNow * (5 + i * 2) + i * 410) % (VW + 520)) - 260;
    const cy = VH * (0.18 + i * 0.27) + Math.sin(tNow * 0.12 + i) * 30;
    const r = 190 + i * 90;
    const g = ctx.createRadialGradient(cx, cy, 10, cx, cy, r);
    g.addColorStop(0, 'rgba(4,16,20,.55)');
    g.addColorStop(1, 'rgba(4,16,20,0)');
    ctx.fillStyle = g;
    ctx.fillRect(cx - r, cy - r, r * 2, r * 2);
  }
  ctx.globalAlpha = 1;

  // 火山灰
  if (profile.key === 'ash') {
    ctx.fillStyle = 'rgba(29,25,23,.55)';
    for (let i = 0; i < 46; i++) {
      const x = ((hash2(i, 7) * VW + tNow * (12 + i % 5 * 4)) % VW);
      const y = ((hash2(i, 11) * VH + tNow * (18 + i % 7 * 5)) % VH);
      const s = 1 + hash2(i, 3) * 2.4;
      ctx.fillRect(x, y, s, s);
    }
    const heat = ctx.createLinearGradient(0, VH, 0, VH * 0.55);
    heat.addColorStop(0, 'rgba(211,83,39,.10)');
    heat.addColorStop(1, 'rgba(211,83,39,0)');
    ctx.fillStyle = heat;
    ctx.fillRect(0, VH * 0.55, VW, VH * 0.45);
  }
  ctx.restore();
}

function drawGrain() {
  if (!grainPattern) {
    const c = document.createElement('canvas');
    c.width = 96; c.height = 96;
    const g = c.getContext('2d');
    const img = g.createImageData(96, 96);
    for (let i = 0; i < img.data.length; i += 4) {
      const v = Math.random() * 255;
      img.data[i] = img.data[i + 1] = img.data[i + 2] = v;
      img.data[i + 3] = 255;
    }
    g.putImageData(img, 0, 0);
    grainPattern = ctx.createPattern(c, 'repeat');
  }
  ctx.save();
  ctx.globalAlpha = 0.036;
  ctx.fillStyle = grainPattern;
  ctx.fillRect(0, 0, VW, VH);
  ctx.restore();
}

function drawDebuffOverlay() {
  if (state.stats.energy <= 0) {
    const g = ctx.createRadialGradient(VW / 2, VH / 2, Math.min(VW, VH) * 0.22, VW / 2, VH / 2, Math.max(VW, VH) * 0.68);
    g.addColorStop(0, 'rgba(0,0,0,0)');
    g.addColorStop(1, 'rgba(0,0,0,.62)');
    ctx.fillStyle = g;
    ctx.fillRect(0, 0, VW, VH);
  }
  if (state.poison > 0) {
    const g = ctx.createRadialGradient(VW / 2, VH / 2, Math.min(VW, VH) * 0.30, VW / 2, VH / 2, Math.max(VW, VH) * 0.72);
    g.addColorStop(0, 'rgba(60,140,70,0)');
    g.addColorStop(1, 'rgba(50,150,60,.20)');
    ctx.fillStyle = g;
    ctx.fillRect(0, 0, VW, VH);
  }
  if (state.stats.hunger <= 0 || state.stats.thirst <= 0) {
    const pulse = 0.10 + Math.abs(Math.sin(tNow * 1.3)) * 0.12;
    ctx.fillStyle = 'rgba(0,0,0,' + pulse + ')';
    [[0.12, 0.18, 90, 60], [0.88, 0.28, 110, 70], [0.2, 0.78, 120, 70], [0.8, 0.82, 90, 55]].forEach(([rx, ry, w, h]) => {
      ctx.beginPath();
      ctx.ellipse(VW * rx, VH * ry, w, h, 0.4, 0, Math.PI * 2);
      ctx.fill();
    });
  }
}

function drawVignette() {
  const g = ctx.createRadialGradient(VW / 2, VH / 2, Math.min(VW, VH) * 0.35, VW / 2, VH / 2, Math.max(VW, VH) * 0.72);
  g.addColorStop(0, 'rgba(0,0,0,0)');
  g.addColorStop(1, 'rgba(1,7,8,.34)');
  ctx.fillStyle = g;
  ctx.fillRect(0, 0, VW, VH);
}

/* --------------------------- 主渲染 --------------------------- */


/* --------------------------- 航行（Sailing Phase） --------------------------- */

let sail = { reefs: [], sharks: [], splashes: [], scroll: 0, rdx: 0, hitCd: 0, spawnCd: 2, sharkCd: 9 };
let boat = null;

function updateSailHud() {
  const pct = clamp(state.sailProgress || 0, 0, 100);
  const bar = $('sailBar');
  const txt = $('sailPct');
  if (bar) bar.style.width = pct.toFixed(1) + '%';
  if (txt) txt.textContent = Math.round(pct) + '%';
}

function updateEscapeHud() {
  const left = Math.max(0, state.escapeTimer || 0);
  const t = $('escapeTime');
  const bar = $('escapeBar');
  if (t) t.textContent = String(Math.ceil(left));
  if (bar) bar.style.width = (left / 120 * 100).toFixed(1) + '%';
}

function startFinale() {
  state.escapeMode = true;
  state.hellMode = true;
  state.escapeTimer = 120;
  state.hellSpawnT = 0.5;
  const p = state.player;
  let bx = dock ? dock.x : p.x + 80;
  let by = dock ? dock.y - 8 : p.y + 40;
  if (!walkableAt(bx, by)) { bx = p.x; by = p.y + 26; }
  boat = { x: bx, y: by };
  $('escapeHud').classList.remove('hidden');
  updateEscapeHud();
  log('上小艇！', 'bad');
  Sfx.alarm();
}

function startSailing(index) {
  saveCurrentIsland();
  closeMap();
  state.phase = 'sailing';
  state.sailTarget = index;
  state.sailProgress = 0;
  state.sailSpeed = 0;
  sail = { reefs: [], sharks: [], splashes: [], scroll: 0, rdx: 0, hitCd: 0, spawnCd: 2, sharkCd: 9 };
  resetTouchInput(true);
  keys.clear();
  $('hud').classList.add('hidden');
  $('quest').classList.add('hidden');
  $('mobileCompass').classList.add('hidden');
  $('touchUI').classList.remove('hidden');
  $('sailHud').classList.remove('hidden');
  const hint = $('sailHint');
  if (hint) hint.textContent = activeInterfaceMode() === 'mobile'
    ? '摇杆划桨 · 疾跑加速 · 互动捅鲨鱼'
    : 'WASD 划桨 · Shift 加速 · E 捅鲨鱼';
  log('出海 → ' + ISLANDS[index].name, 'warn');
  Sfx.playOcean();
  updateSailHud();
}

function sailHurt(amount) {
  state.stats.health = Math.max(0, state.stats.health - amount);
  state.hurt = Math.max(state.hurt, 0.95);
  state.shake = Math.max(state.shake, 0.55);
  Sfx.hurt();
  if (state.stats.health <= 0) {
    endGame(false, {
      kicker: 'LOST AT SEA · 怒海孤舟',
      title: '怒海孤舟',
      text: '海浪吞没了你的木筏，也吞没了你最后的希望。'
    });
  }
}

function sailPokeShark() {
  if (!state.tools.spear) { log('需要长矛', 'warn'); return; }
  let best = null;
  sail.sharks.forEach(sh => {
    if (best === null || Math.abs(sh.y) < Math.abs(best.y)) best = sh;
  });
  if (!best || Math.abs(best.y) > 140) { log('没够着', 'warn'); return; }
  best.gone = true;
  sail.sharks = sail.sharks.filter(sh => !sh.gone);
  state.shake = Math.max(state.shake, 0.25);
  state.sailProgress = Math.min(100, (state.sailProgress || 0) + 3);
  Sfx.chop();
  log('捅走鲨鱼', 'good');
}

function startEscape() {
  state.escapeMode = true;
  state.sailEmergency = true;
  state.flash = 1;
  state.hurt = 1;
  state.shake = Math.max(state.shake, 0.6);
  Sfx.alarm();
  log('立刻返航！', 'bad');
  state.sailTarget = 0;
  state.sailProgress = 0;
  state.phase = 'sailing';
  sail = { reefs: [], sharks: [], splashes: [], scroll: 0, rdx: 0, hitCd: 0, spawnCd: 99, sharkCd: 99 };
  resetTouchInput(true);
  keys.clear();
  $('hud').classList.add('hidden');
  $('quest').classList.add('hidden');
  $('sailHud').classList.remove('hidden');
  updateSailHud();
  setTimeout(() => {
    if (state.phase === 'sailing') log('船不靠岸！回坠机岛！', 'bad');
  }, 900);
}

function updateSailing(dt) {
  if (state.sailEmergency) {
    state.hurt = Math.max(0, state.hurt - dt * 1.7);
    state.flash = Math.max(0, state.flash - dt);
    state.sailProgress = Math.min(100, (state.sailProgress || 0) + dt * 42);
    sail.scroll += dt * 240;
    updateSailHud();
    if (state.sailProgress >= 100) finishSailing();
    return;
  }
  state.hurt = Math.max(0, state.hurt - dt * 1.7);
  state.shake = Math.max(0, state.shake - dt * 2.6);
  state.flash = Math.max(0, state.flash - dt * 2.5);

  let dx = 0, dy = 0;
  if (keys.has('KeyA') || keys.has('ArrowLeft')) dx -= 1;
  if (keys.has('KeyD') || keys.has('ArrowRight')) dx += 1;
  if (keys.has('KeyW') || keys.has('ArrowUp')) dy -= 1;
  if (keys.has('KeyS') || keys.has('ArrowDown')) dy += 1;
  dx += touchInput.x || 0;
  dy += touchInput.y || 0;
  let mag = Math.min(1, Math.hypot(dx, dy));
  const storm = state.weather === 'storm';
  const sprintKey = keys.has('ShiftLeft') || keys.has('ShiftRight') || touchSprint;
  let paddle = 0;

  if (mag > 0.08) {
    const sprinting = sprintKey && state.stats.energy > 2;
    paddle = (sprinting ? 1 : 0.62) * mag;
    state.stats.energy = clamp(state.stats.energy - (sprinting ? 0.55 : 0.18) * dt, 0, 100);
    state.sailProgress = Math.min(100, (state.sailProgress || 0) + dt * (sprinting ? 5.4 : 3.4) * (storm ? 0.6 : 1));
    sail.rdx = clamp(sail.rdx + dx * 150 * dt, -160, 160);
  } else {
    sail.rdx *= 0.92;
  }
  state.sailSpeed = paddle;
  sail.scroll += dt * (70 + paddle * 170 + (storm ? 130 : 0));
  sail.hitCd = Math.max(0, sail.hitCd - dt);
  sail.spawnCd -= dt;
  sail.sharkCd -= dt;

  // 暗礁
  if (sail.spawnCd <= 0) {
    sail.spawnCd = 2.2 + Math.random() * 2.4;
    sail.reefs.push({ x: (Math.random() * 2 - 1) * 230, y: 780, r: 26 + Math.random() * 18, rot: Math.random() * 6.28 });
  }
  // 鲨鱼
  if (sail.sharkCd <= 0) {
    sail.sharkCd = 9 + Math.random() * 6;
    sail.sharks.push({ x: (Math.random() < 0.5 ? -1 : 1) * 300, y: 660, biteCd: 1.5, gone: false });
  }

  const approach = paddle * 320 + 45;
  sail.reefs.forEach(r => {
    r.y -= approach * dt;
    if (r.y < -70) r.gone = true;
    if (sail.hitCd <= 0 && Math.abs(r.y) < 42 && Math.abs(r.x - sail.rdx) < r.r + 16) {
      sail.hitCd = 1.3;
      state.shake = Math.max(state.shake, 0.7);
      sailHurt(10);
      log('撞礁！', 'bad');
      r.gone = true;
    }
  });
  sail.reefs = sail.reefs.filter(r => !r.gone);

  sail.sharks.forEach(sh => {
    sh.y -= 115 * dt;
    sh.x += (sail.rdx - sh.x) * Math.min(1, dt * 1.1);
    sh.biteCd = Math.max(0, (sh.biteCd || 0) - dt);
    if (sh.y < 40 && sh.y > -30 && sh.biteCd <= 0) {
      sh.biteCd = 2.6;
      state.shake = Math.max(state.shake, 0.55);
      sailHurt(8);
      log('鲨鱼咬筏！', 'bad');
    }
    if (sh.y < -140) sh.gone = true;
  });
  sail.sharks = sail.sharks.filter(s => !s.gone);

  if (paddle > 0 && Math.random() < dt * 24) {
    capPush(sail.splashes, {
      x: (Math.random() < 0.5 ? -1 : 1) * (34 + Math.random() * 22),
      y: 8 + Math.random() * 12,
      vx: (Math.random() * 2 - 1) * 40,
      vy: -30 - Math.random() * 50,
      life: 0.45 + Math.random() * 0.25,
      max: 0.7
    }, CAP_SPLASH);
  }
  sail.splashes.forEach(sp => { sp.life -= dt; sp.x += sp.vx * dt; sp.y += sp.vy * dt; });
  sail.splashes = sail.splashes.filter(sp => sp.life > 0);

  updateSailHud();
  if ((state.sailProgress || 0) >= 100) finishSailing();
}

function finishSailing() {
  const idx = state.sailTarget;
  const isl = ISLANDS[idx];
  const firstVisit = !state.visited[idx];
  state.phase = 'playing';
  state.sailProgress = 0;
  $('sailHud').classList.add('hidden');
  const hint2 = $('sailHint');
  if (hint2) hint2.textContent = 'WASD 划桨 · Shift 加速 · E 捅鲨鱼';
  $('hud').classList.remove('hidden');
  $('quest').classList.remove('hidden');
  $('mobileCompass').classList.remove('hidden');
  $('touchUI').classList.remove('hidden');
  loadIsland(idx);
  state.clock = (state.clock + 55) % 1440;
  state.stats.energy = clamp(state.stats.energy - 5, 0, 100);
  state.stats.hunger = clamp(state.stats.hunger - 3, 0, 100);
  state.stats.thirst = clamp(state.stats.thirst - 5, 0, 100);
  if (isl.key === 'signal') {
    state.weather = 'storm';
    state.weatherTimer = 120;
    state.flash = 1;
    log('风暴锁岛', 'bad');
  }
  log('上岸了', 'good');
  Sfx.playItem();
  if (state.sailEmergency) {
    state.sailEmergency = false;
    startFinale();
    return;
  }
  if (firstVisit) {
    setTimeout(() => {
      if (state.phase !== 'playing' || uiModal) return;
      showStory('NEW SHORE · ' + isl.en, isl.name, [isl.intro], () => {
        if (isl.key === 'signal') log('北面高地', 'good');
        if (isl.key === 'mist') log('西岸有营地', 'warn');
        if (isl.key === 'reef') log('东侧海蚀洞', 'warn');
        if (isl.key === 'cove') log('西岸货轮', 'warn');
        if (isl.key === 'ash') log('废墟有模块', 'bad');
      });
    }, 420);
  }
}

function renderSailing() {
  const storm = state.weather === 'storm';
  const w = VW, h = VH;
  const sx = state.shake > 0 ? Math.sin(tNow * 74) * state.shake * 14 : 0;
  const sy = state.shake > 0 ? Math.cos(tNow * 61) * state.shake * 10 : 0;

  const g = ctx.createLinearGradient(0, 0, 0, h);
  g.addColorStop(0, storm ? '#031018' : '#06222f');
  g.addColorStop(1, storm ? '#010a10' : '#0b3d4e');
  ctx.fillStyle = g;
  ctx.fillRect(0, 0, w, h);

  // 滚动海浪线
  ctx.save();
  ctx.translate(sx, sy);
  ctx.strokeStyle = storm ? 'rgba(120,160,180,.16)' : 'rgba(140,200,215,.2)';
  ctx.lineWidth = 2;
  const gap = 46;
  for (let i = -2; i < h / gap + 2; i++) {
    const y = ((i * gap) + (sail.scroll % gap)) % (h + gap) - gap;
    ctx.beginPath();
    for (let x = -20; x <= w + 20; x += 20) {
      const yy = y + Math.sin((x + tNow * 40 + i * 30) * 0.02) * 6;
      if (x === -20) ctx.moveTo(x, yy); else ctx.lineTo(x, yy);
    }
    ctx.stroke();
  }
  ctx.restore();

  const cx = w / 2, cy = h * 0.55;

  // 暗礁
  sail.reefs.forEach(r => {
    ctx.save();
    ctx.translate(cx + r.x + sx, cy + r.y * 0.85 + sy);
    ctx.rotate(r.rot);
    ctx.fillStyle = storm ? '#0b0f12' : '#14191c';
    ctx.beginPath();
    ctx.moveTo(-r.r, r.r * 0.6);
    ctx.lineTo(-r.r * 0.5, -r.r);
    ctx.lineTo(r.r * 0.4, -r.r * 0.7);
    ctx.lineTo(r.r, r.r * 0.5);
    ctx.closePath();
    ctx.fill();
    ctx.strokeStyle = 'rgba(200,215,220,.22)';
    ctx.lineWidth = 2;
    ctx.stroke();
    ctx.restore();
  });

  // 鲨鱼鳍
  sail.sharks.forEach(sh => {
    const fx = cx + sh.x + sx;
    const fy = cy + sh.y * 0.85 + sy;
    ctx.fillStyle = storm ? '#0d1417' : '#182126';
    ctx.beginPath();
    ctx.moveTo(fx - 13, fy);
    ctx.quadraticCurveTo(fx, fy - 27, fx + 13, fy);
    ctx.closePath();
    ctx.fill();
    ctx.strokeStyle = 'rgba(230,240,240,.32)';
    ctx.lineWidth = 1.5;
    ctx.stroke();
  });

  // 木筏与玩家
  const bob = Math.sin(tNow * 2.1) * 3;
  const rx = cx + sail.rdx + sx;
  const ry = cy + bob + sy;
  ctx.save();
  ctx.translate(rx, ry);
  ctx.fillStyle = 'rgba(0,0,0,.32)';
  ctx.beginPath(); ctx.ellipse(0, 18, 72, 16, 0, 0, Math.PI * 2); ctx.fill();
  ctx.fillStyle = '#6b4b2f';
  ctx.fillRect(-48, -10, 96, 20);
  ctx.strokeStyle = '#8a6238';
  ctx.lineWidth = 2;
  for (let i = -40; i <= 40; i += 16) {
    ctx.beginPath(); ctx.moveTo(i, -10); ctx.lineTo(i, 10); ctx.stroke();
  }
  ctx.fillStyle = '#a84430';
  ctx.beginPath(); ctx.ellipse(0, -17, 7.5, 9.5, 0, 0, Math.PI * 2); ctx.fill();
  ctx.fillStyle = '#d7a87c';
  ctx.beginPath(); ctx.arc(0, -28, 6.2, 0, Math.PI * 2); ctx.fill();
  ctx.fillStyle = '#34251c';
  ctx.beginPath(); ctx.arc(0, -30, 6.3, Math.PI, Math.PI * 2); ctx.fill();
  const stroke = Math.sin(tNow * 7) * 12 * (state.sailSpeed || 0);
  ctx.strokeStyle = '#8a6238';
  ctx.lineWidth = 2.5;
  ctx.beginPath(); ctx.moveTo(-6, -16); ctx.lineTo(-27, 8 + stroke); ctx.stroke();
  ctx.beginPath(); ctx.moveTo(6, -16); ctx.lineTo(27, 8 - stroke); ctx.stroke();
  ctx.restore();

  // 水花
  sail.splashes.forEach(sp => {
    ctx.fillStyle = 'rgba(225,242,246,' + Math.max(0, Math.min(1, sp.life / (sp.max || 0.7))) + ')';
    ctx.beginPath(); ctx.arc(rx + sp.x, ry + sp.y, 2.2, 0, Math.PI * 2); ctx.fill();
  });

  // 风暴：变黑 + 视野受限
  if (storm) {
    ctx.fillStyle = 'rgba(2,10,16,.35)';
    ctx.fillRect(0, 0, w, h);
    const vg = ctx.createRadialGradient(w / 2, h / 2, Math.min(w, h) * 0.16, w / 2, h / 2, Math.max(w, h) * 0.62);
    vg.addColorStop(0, 'rgba(0,0,0,0)');
    vg.addColorStop(1, 'rgba(0,0,0,.74)');
    ctx.fillStyle = vg;
    ctx.fillRect(0, 0, w, h);
  }
  if (state.hurt > 0) {
    ctx.fillStyle = 'rgba(150,28,20,' + (state.hurt * 0.22) + ')';
    ctx.fillRect(0, 0, w, h);
  }
  if (state.flash > 0) {
    ctx.fillStyle = 'rgba(218,236,236,' + (state.flash * 0.18) + ')';
    ctx.fillRect(0, 0, w, h);
  }
}

function render() {
  ctx.setTransform(DPR, 0, 0, DPR, 0, 0);
  ctx.clearRect(0, 0, VW, VH);
  // 背景海水
  ctx.fillStyle = '#092f43';
  ctx.fillRect(0, 0, VW, VH);

  if (state.phase === 'sailing') { renderSailing(); return; }
  if (!map.length) return;

  const shake = state.shake > 0 ? state.shake : 0;
  const shakeX = Math.sin(tNow * 74) * shake * 18;
  const shakeY = Math.cos(tNow * 61) * shake * 12;
  ctx.save();
  ctx.translate(-camera.x + shakeX, -camera.y + shakeY);
  drawTiles();
  drawHillMarker();
  drawStorySites();
  if (caveEntrance && !inCave) drawCaveEntrance();
  drawDock();
  if (boat) drawBoat();
  drawWreck();
  drawRocks();

  const drawables = [];
  for (const n of nodes) {
    if (n.x < camera.x - 120 || n.x > camera.x + VW + 120 || n.y < camera.y - 160 || n.y > camera.y + VH + 120) continue;
    drawables.push({ y: n.y, fn: () => drawNode(n) });
  }
  fires.forEach(f => drawables.push({ y: f.y, fn: () => drawFire(f) }));
  shelters.forEach(s => drawables.push({ y: s.y, fn: () => drawShelter(s) }));
  walls.forEach(w => drawables.push({ y: w.y, fn: () => drawWall(w) }));
  traps.forEach(tr => drawables.push({ y: tr.y, fn: () => drawTrap(tr) }));
  loreSites.forEach(l => { if (!l.got) drawables.push({ y: l.y, fn: () => drawLore(l) }); });
  partSites.forEach(pp => { if (!pp.taken && partUnlocked(pp)) drawables.push({ y: pp.y, fn: () => drawPart(pp) }); });
  enemies.forEach(e => drawables.push({ y: e.y, fn: () => drawEnemy(e) }));
  if (beacon) drawables.push({ y: beacon.y, fn: drawBeacon });
  drawables.push({ y: state.player.y, fn: drawPlayer });
  drawables.sort((a, b) => a.y - b.y);
  drawables.forEach(d => d.fn());

  // 岸边水光
  ctx.restore();

  drawNight();
  if (inCave) inCaveDarkness();
  drawSanity();
  if (inCargoHold()) {
    const ps = worldToScreen(state.player.x, state.player.y);
    const hasTorch = !!state.tools.torch;
    const rr = hasTorch ? 210 : 80;
    const dark = hasTorch ? 0.74 : 0.94;
    if (hasTorch) {
      // 暖黄火光：随时间轻微闪烁
      const flick = 0.92 + Math.sin(tNow * 9) * 0.05 + Math.sin(tNow * 23.7) * 0.03;
      ctx.save();
      ctx.globalCompositeOperation = 'lighter';
      const warm = ctx.createRadialGradient(ps.x, ps.y, 10, ps.x, ps.y, 240 * flick);
      warm.addColorStop(0, 'rgba(255,198,124,.30)');
      warm.addColorStop(0.45, 'rgba(240,162,82,.14)');
      warm.addColorStop(1, 'rgba(240,162,82,0)');
      ctx.fillStyle = warm;
      ctx.fillRect(0, 0, VW, VH);
      ctx.restore();
    }
    const g = ctx.createRadialGradient(ps.x, ps.y, rr * 0.16, ps.x, ps.y, rr);
    g.addColorStop(0, `rgba(0,0,0,${dark * 0.35})`);
    g.addColorStop(0.62, `rgba(0,0,0,${dark})`);
    g.addColorStop(1, 'rgba(0,0,0,1)');
    ctx.fillStyle = g;
    ctx.fillRect(0, 0, VW, VH);
  }
  drawRain();
  drawAtmosphere();
  const islandProfile = ISLANDS[state.currentIsland] || ISLANDS[0];
  if (islandProfile.tint) {
    ctx.fillStyle = islandProfile.tint;
    ctx.fillRect(0, 0, VW, VH);
  }
  if (islandProfile.key === 'mist') {
    const fog = ctx.createRadialGradient(VW * 0.25, VH * 0.35, 20, VW * 0.25, VH * 0.35, VW * 0.7);
    fog.addColorStop(0, 'rgba(196,211,201,.055)');
    fog.addColorStop(1, 'rgba(196,211,201,0)');
    ctx.fillStyle = fog; ctx.fillRect(0, 0, VW, VH);
  }
  const threat = enemies.reduce((min, e) => {
    if (e.dead) return min;
    return Math.min(min, dist(state.player.x, state.player.y, e.x, e.y));
  }, Infinity);
  if (threat < 210) {
    const g = ctx.createRadialGradient(VW / 2, VH / 2, Math.min(VW, VH) * 0.28, VW / 2, VH / 2, Math.max(VW, VH) * 0.7);
    g.addColorStop(0, 'rgba(130,20,14,0)');
    g.addColorStop(1, `rgba(130,20,14,${0.10 + (1 - threat / 210) * 0.13})`);
    ctx.fillStyle = g; ctx.fillRect(0, 0, VW, VH);
  }
  if (state.hurt > 0) {
    ctx.fillStyle = `rgba(150,28,20,${state.hurt * 0.20})`;
    ctx.fillRect(0, 0, VW, VH);
  }
  if (state.flash > 0) {
    ctx.fillStyle = `rgba(218,236,236,${state.flash * 0.22})`;
    ctx.fillRect(0, 0, VW, VH);
  }
  drawFloats();
  drawParticles();
  caveParticles.forEach(p => {
    const sp = worldToScreen(p.x, p.y);
    ctx.fillStyle = 'rgba(220,240,250,' + Math.max(0, p.life / 1.6) * 0.5 + ')';
    ctx.beginPath(); ctx.arc(sp.x, sp.y, 2, 0, Math.PI * 2); ctx.fill();
  });
  drawVignette();
  drawDebuffOverlay();
  drawGrain();
  // 雾林：整屏浓雾
  if ((ISLANDS[state.currentIsland] || ISLANDS[0]).key === 'mist') {
    ctx.fillStyle = 'rgba(180,180,180,.35)';
    ctx.fillRect(0, 0, VW, VH);
  }
}

/* --------------------------- 存档 --------------------------- */

const SAVE_KEY = 'last_shore_save';
const ACHV_KEY = 'last_shore_achv';
const ACHV_NAMES = { first_blood: '首次击杀', dark_walker: '黑暗行者', survivor: '幸存者' };
const HIDDEN_TEXT = '救援船靠岸了。但走下来的不是平民，而是穿着防化服、端着步枪的军人。他们粗暴地收走了你的黑匣子，把你按在担架上。你听见领队低声说：‘确认海燕 704 的残骸无人生还，带他走。’ 你活下来了，但这片海里的秘密，永远不见天日。';

function loadAchievements() {
  try { state.achievements = Object.assign({}, JSON.parse(localStorage.getItem(ACHV_KEY) || '{}')); } catch (e) { state.achievements = {}; }
}
loadAchievements();

function saveAchievements() {
  try { localStorage.setItem(ACHV_KEY, JSON.stringify(state.achievements)); } catch (e) { /* 忽略 */ }
}

function unlockAchievement(id, title) {
  if (!state.achievements || state.achievements[id]) return false;
  state.achievements[id] = Date.now();
  if (!state.runAchv) state.runAchv = {};
  state.runAchv[id] = true;
  saveAchievements();
  const el = document.createElement('div');
  el.className = 'achv-toast';
  const head = document.createElement('b');
  head.textContent = '⭐ 成就解锁';
  const body = document.createElement('span');
  body.textContent = title;
  el.appendChild(head);
  el.appendChild(body);
  document.body.appendChild(el);
  requestAnimationFrame(() => el.classList.add('show'));
  setTimeout(() => {
    el.classList.remove('show');
    setTimeout(() => el.remove(), 500);
  }, 3200);
  return true;
}
const END_TEXT = '刺眼的探照灯从海平线上扫来，伴随着低沉的汽笛声。你瘫坐在高地上，看着烽火台最后一根木柴烧成灰烬。救援船的舷梯放了下来……你活下来了，但那些被埋在火山灰和旧日志里的秘密，也许永远都不会有人知道了。';

function saveGame() {
  if (state.phase !== 'playing' || state.escapeMode || inCave) return false;
  try {
    saveCurrentIsland();
    // 深拷贝后剔除临时数据；islandCache 是 Map，序列化前转数组
    const snap = JSON.parse(JSON.stringify(state));
    snap.floats = [];
    snap.warnings = {};
    snap.saveTimer = 0;
    localStorage.setItem(SAVE_KEY, JSON.stringify({
      v: 1,
      at: Date.now(),
      state: snap,
      islands: Array.from(islandCache.entries())
    }));
    return true;
  } catch (e) {
    return false;
  }
}

function loadGame() {
  let data = null;
  try { data = JSON.parse(localStorage.getItem(SAVE_KEY) || 'null'); } catch (e) { data = null; }
  if (!data || !data.state) return false;
  try {
    Object.assign(state, data.state);
    state.floats = [];
    state.warnings = {};
    state.saveTimer = 0;
    islandCache.clear();
    (data.islands || []).forEach(entry => {
      if (!Array.isArray(entry)) return;
      islandCache.set(Number(entry[0]), entry[1]);
    });
    uiModal = null;
    $('start').classList.add('hidden');
    loadIsland(state.currentIsland);
    Sfx.playOcean();
    particles = [];
    rocks = [];
    state.phase = 'playing';
    updateHUD();
    refreshQuests();
    log('继续上局存档');
    return true;
  } catch (e) {
    return false;
  }
}

function clearSave() {
  try { localStorage.removeItem(SAVE_KEY); } catch (e) { /* 忽略 */ }
}

function hasSave() {
  try { return !!localStorage.getItem(SAVE_KEY); } catch (e) { return false; }
}

function syncMenuButtons() {
  const con = $('continueBtn');
  const fresh = $('newGameBtn');
  const normal = $('startBtn');
  if (!con || !fresh || !normal) return;
  const saved = hasSave();
  con.classList.toggle('hidden', !saved);
  fresh.classList.toggle('hidden', !saved);
  normal.classList.toggle('hidden', saved);
}

const ENDINGS = {
  A: { kicker: 'ERASED · 被抹去的幸存者', title: '被抹去的幸存者', tone: 'normal',
    text: '你被捞上了军方的快艇。有人给你披上毯子，递来一杯热可可。你太渴了，一口气喝光。三分钟后，你沉沉睡去。新闻里播报：‘海燕704航班确认无人生还。’' },
  B: { kicker: 'THE SCAR · 带血的真相', title: '带血的真相', tone: 'dark',
    text: '记者接走了你。真相曝光了。三年后，你死在出租屋里。警察说是酗酒过度。没人再提那座岛上的事，仿佛它从来没存在过。' },
  C: { kicker: 'THE WATCHER · 新的守望者', title: '新的守望者', tone: 'green',
    text: '你砸了电台。外面的世界太吵了。你抓起泥涂在脸上。又一架飞机掉进海里。你兴奋地发出嘶吼，向海边冲去。' },
  D: { kicker: 'DEEP SEA · 深海之梦', title: '深海之梦', tone: 'dark',
    text: '你看到白衣服的乘务员在向你招手。你微笑着走进水里。海水灌进肺里的时候，你终于觉得，不冷了，也不饿了。' }
};
const LORE_TOTAL = STORY_ORDER.reduce((n, k) => n + STORY_DB[k].lore.length, 0);

function loreCount() {
  return Object.keys(state.lore || {}).filter(id => !!LORE_INDEX[id]).length;
}

function openEndingChoice() {
  if (uiModal === 'book') closeBook();
  uiModal = 'ending';
  const count = loreCount();
  const canB = count >= 4 || (state.inv.blackbox || 0) > 0;
  const canC = count >= LORE_TOTAL;
  const b = $('choiceB'), c = $('choiceC');
  b.disabled = !canB;
  c.disabled = !canC;
  $('choiceBNote').textContent = canB ? '证据充足' : '证据不足（还需 ' + Math.max(0, 4 - count) + ' 份档案）';
  $('choiceCNote').textContent = canC ? '你已读完全部档案' : '档案不全（' + count + '/' + LORE_TOTAL + '）';
  $('endingChoiceModal').classList.remove('hidden');
}

function chooseEnding(kind) {
  state.endingChoice = kind;
  $('endingChoiceModal').classList.add('hidden');
  if (kind === 'C') {
    uiModal = null;
    log('砸了电台', 'warn');
    showStory('ENDING · 新的守望者', '拆毁通讯设备', [ENDINGS.C.text], () => {
      showEndModal('C');
    });
    return;
  }
  uiModal = null;
  buildBeacon();
}

function showEndModal(kind) {
  state.phase = 'end';
  state.resting = false;
  state.totalDays = state.day;
  uiModal = null;
  Sfx.ambientStop();
  clearSave();
  $('finale').classList.add('hidden');
  $('end').classList.add('hidden');
  $('quest').classList.remove('mobile-open');
  const key = ENDINGS[kind || state.endingChoice] ? (kind || state.endingChoice) : 'A';
  const E = ENDINGS[key];
  $('endModalText').textContent = E.text;
  $('endModalKicker').textContent = E.kicker;
  $('endModalTitle').textContent = E.title;
  const modal = $('endModal');
  modal.classList.toggle('hidden-ending', E.tone === 'dark');
  modal.classList.toggle('ending-green', E.tone === 'green');
  const s = state.stats;
  const status = (s.hunger > 0 ? '没饿死' : '饿过') + '、' + (s.warmth > 0 ? '没冻死' : '冻过');
  $('endModalStats').innerHTML = `
    <div><b>${state.day}</b><span>存活天数</span></div>
    <div><b>${state.kills}</b><span>击杀野兽</span></div>
    <div><b>${state.totalWoodGathered || 0}</b><span>木材</span></div>
    <div><b>${state.totalFishCaught || 0}</b><span>捕鱼</span></div>
    <div><b>${Math.round(s.health)}</b><span>剩余生命</span></div>
    <div><b>${status}</b><span>最终状态</span></div>`;
  $('endModalRecord').innerHTML = '最终记录 · 存活 <b>' + state.day + '</b> 天 · 档案 <b>'
    + loreCount() + '/' + LORE_TOTAL + '</b> · 频道 <b>'
    + ({ A: '公开求救', B: '民用频道', C: '拆毁电台', D: '无' }[key]) + '</b>';
  const got = Object.keys(ACHV_NAMES).filter(id => state.runAchv && state.runAchv[id]);
  $('endModalAchieve').innerHTML = '成就 <b>' + got.length + '/3</b>'
    + (got.length ? ' · ' + got.map(id => ACHV_NAMES[id]).join('、') : '')
    + (got.length === 3 ? ' <span class="crown">👑</span>' : '');
  $('endModal').classList.remove('hidden');
}

/* --------------------------- 流程与主循环 --------------------------- */

function startGame() {
  if (state.phase !== 'menu') return;
  state.phase = 'playing';
  state.runAchv = {};
  Sfx.playOcean();
  $('start').classList.add('hidden');
  log('你醒了', 'warn');
  log('先搜残骸', 'warn');
  setTimeout(() => {
    if (activeInterfaceMode() === 'mobile') log('Tab 手册');
    else log('Tab 手册');
  }, 1400);
  refreshQuests();
  updateHUD();
  if (!guideSeen()) {
    setTimeout(() => {
      if (state.phase === 'playing' && !uiModal) openGuide(0);
    }, 650);
  }
}

function endGame(won, custom) {
  if (state.phase === 'end') return;
  state.phase = 'end';
  state.resting = false;
  $('sailHud').classList.add('hidden');
  Sfx.ambientStop();
  clearSave();
  uiModal = null;
  resetTouchInput(true);
  $('quest').classList.remove('mobile-open');
  $('finale').classList.add('hidden');
  $('end').classList.remove('hidden');
  $('endKicker').textContent = (custom && custom.kicker) || (won ? 'RESCUED · 获救' : 'THE END · 长眠于此');
  $('endTitle').textContent = (custom && custom.title) || (won ? '你获救了' : '你倒下了');
  $('endText').textContent = (custom && custom.text) || (won
    ? '救援船的汽笛穿过晨雾。你带回了黑匣子、线圈、蓄电池、柴油和点火模块，也带回了那本 1987 年的日志。岛上还有人没能等到这一天——但这一次，信号传出去了。'
    : '海风还在吹，潮水照常涨落。下一次，记得在太阳落下之前把火生起来，也别忘了林子里的东西。');
  $('endStats').innerHTML = `<div><b>${state.day}</b><span>生存天数</span></div>
    <div><b>${fires.length}</b><span>点燃篝火</span></div>
    <div><b>${state.kills}</b><span>击退野兽</span></div>
    <div><b>${state.visited.filter(Boolean).length}/6</b><span>探索岛屿</span></div>
    <div><b>${storyPartsFound()}/5</b><span>无线电部件</span></div>`;
}

function winGame() {
  if (state.phase !== 'playing') return;
  state.rescued = true;
  state.totalDays = state.day;
  const key = state.endingChoice === 'B' ? 'B' : 'A';
  showEndModal(key);
}

function closeModal() {
  if (uiModal === 'book') closeBook();
  else if (uiModal === 'confirm') closeConfirm();
  else if (uiModal === 'guide') closeGuide();
  else if (uiModal === 'story') closeStory();
}

/* --------------------------- 事件绑定 --------------------------- */

$('startBtn').addEventListener('click', startGame);
$('continueBtn').addEventListener('click', () => {
  if (!loadGame()) { clearSave(); syncMenuButtons(); }
});
$('newGameBtn').addEventListener('click', () => { clearSave(); location.reload(); });
$('menuHelpBtn').addEventListener('click', openHelp);
$('volSlider').addEventListener('input', e => {
  Sfx.init();
  Sfx.resume();
  Sfx.setVolume(Number(e.target.value) / 100);
});
$('endMenuBtn').addEventListener('click', () => { clearSave(); location.reload(); });
$('debuffBar').addEventListener('click', e => {
  const el = e.target.closest('.debuff');
  if (!el) return;
  const open = el.classList.contains('show-tip');
  document.querySelectorAll('.debuff.show-tip').forEach(x => x.classList.remove('show-tip'));
  if (!open) el.classList.add('show-tip');
});
$('confirmYes').addEventListener('click', () => { if (confirmYesCallback) confirmYesCallback(); });
$('confirmNo').addEventListener('click', closeConfirm);
document.querySelectorAll('[data-ending]').forEach(btn => {
  btn.addEventListener('click', () => {
    if (btn.disabled) return;
    chooseEnding(btn.dataset.ending);
  });
});

// 音效：首次点击/按键后再初始化，绕过浏览器自动播放限制
$('muteBtn').addEventListener('click', () => {
  Sfx.init();
  Sfx.resume();
  Sfx.toggleMute();
});
const unlockAudio = () => { Sfx.init(); Sfx.resume(); };
function resumeAudio() {
  try {
    if (Sfx.ctx && Sfx.ctx.state !== 'running') Sfx.ctx.resume().catch(() => {});
  } catch (e) { /* 忽略 */ }
}
document.addEventListener('visibilitychange', () => { if (!document.hidden) resumeAudio(); });
window.addEventListener('pageshow', resumeAudio);
window.addEventListener('focus', resumeAudio);
window.addEventListener('pointerdown', unlockAudio, { passive: true });
window.addEventListener('keydown', unlockAudio);
$('restartBtn').addEventListener('click', () => location.reload());
$('craftBtn').addEventListener('click', () => openBook('notes'));
$('restBtn').addEventListener('click', toggleRest);
$('closeBook').addEventListener('click', closeBook);
document.querySelectorAll('.book-tab').forEach(b => b.addEventListener('click', () => switchBookTab(b.dataset.tab)));
$('helpBtn').addEventListener('click', openHelp);
$('helpOk').addEventListener('click', closeHelp);
$('startGuideBtn').addEventListener('click', () => openGuide(0));
$('guideFromHelp').addEventListener('click', () => {
  closeHelp();
  openGuide(0);
});
$('closeGuide').addEventListener('click', () => closeGuide());
$('guideSkip').addEventListener('click', () => closeGuide());
$('guideNext').addEventListener('click', nextGuide);
$('guidePrev').addEventListener('click', prevGuide);
$('closeStory').addEventListener('click', closeStory);
$('storyOk').addEventListener('click', closeStory);
$('mapGrid').addEventListener('click', e => {
  const card = e.target.closest('[data-island]');
  if (!card || card.disabled) return;
  travelTo(Number(card.dataset.island));
});
$('modeBtn').addEventListener('click', cycleInterfaceMode);
$('startModeBtn').addEventListener('click', cycleInterfaceMode);
$('mobileQuestBtn').addEventListener('click', () => {
  if (state.phase !== 'playing') return;
  $('quest').classList.toggle('mobile-open');
});
canvas.addEventListener('pointerdown', () => $('quest').classList.remove('mobile-open'));

$('craftGrid').addEventListener('click', e => {
  const btn = e.target.closest('[data-craft]');
  if (btn && !btn.disabled) craft(btn.dataset.craft);
});
$('inventory').addEventListener('click', e => {
  const slot = e.target.closest('[data-item]');
  if (!slot) return;
  useItem(slot.dataset.item);
  slot.classList.add('flash');
  setTimeout(() => slot.classList.remove('flash'), 420);
});

window.addEventListener('keydown', e => {
  if (['ArrowUp', 'ArrowDown', 'ArrowLeft', 'ArrowRight', 'Space'].includes(e.code)) e.preventDefault();
  if (uiModal === 'guide') {
    if (e.code === 'ArrowLeft') { prevGuide(); return; }
    if (e.code === 'Enter' || e.code === 'Space' || e.code === 'ArrowRight') { nextGuide(); return; }
    if (e.code === 'Escape') { closeGuide(); return; }
    return;
  }
  if (e.code === 'Enter') {
    if (uiModal === 'story') { closeStory(); return; }
    if (state.phase === 'menu' && !uiModal) { if (hasSave()) loadGame(); else startGame(); }
    else if (state.phase === 'end') location.reload();
    return;
  }
  if (e.code === 'Tab') {
    e.preventDefault();
    if (uiModal === 'book') closeBook();
    else if (!uiModal && (state.phase === 'playing' || state.phase === 'menu')) openBook('notes');
    return;
  }
  if (state.phase === 'sailing') {
    if (['KeyW', 'KeyA', 'KeyS', 'KeyD', 'ArrowUp', 'ArrowDown', 'ArrowLeft', 'ArrowRight', 'ShiftLeft', 'ShiftRight'].includes(e.code)) keys.add(e.code);
    if (e.code === 'KeyE' && !e.repeat) sailPokeShark();
    return;
  }
  if (state.phase !== 'playing') return;
  if (e.code === 'Escape') {
    if (uiModal) closeModal();
    return;
  }
  if (uiModal) {
    if (uiModal === 'story' && (e.code === 'KeyE' || e.code === 'Space')) { closeStory(); return; }
    if (uiModal === 'book') {
      if (e.code === 'KeyC') switchBookTab('craft');
      if (e.code === 'KeyM') switchBookTab('map');
    }
    return;
  }
  if (e.code === 'KeyC') { openCraft(); return; }
  if (e.code === 'KeyM') { openMap(); return; }
  if (e.code === 'KeyR') { toggleRest(); return; }
  if (e.code === 'KeyE') { if (!e.repeat) interact(); return; }
  if (e.code === 'KeyH') { openHelp(); return; }
  if (['KeyW', 'KeyA', 'KeyS', 'KeyD', 'ArrowUp', 'ArrowDown', 'ArrowLeft', 'ArrowRight', 'ShiftLeft', 'ShiftRight'].includes(e.code)) {
    keys.add(e.code);
  }
});
window.addEventListener('keyup', e => { keys.delete(e.code); });
window.addEventListener('blur', () => { keys.clear(); resetTouchInput(); });

// 点击模态背景关闭
document.querySelectorAll('.modal').forEach(m => {
  m.addEventListener('mousedown', e => { if (e.target === m) closeModal(); });
});

/* --------------------------- 启动 --------------------------- */

let perfAcc = 0, perfFrames = 0;
function perfSample(dt) {
  perfAcc += dt;
  perfFrames++;
  if (perfAcc < 2) return;
  const fps = perfFrames / perfAcc;
  perfAcc = 0; perfFrames = 0;
  if (fps < 45 && perfScale > 0.62) { perfScale = 0.62; resize(); }
  else if (fps < 30 && perfScale > 0.45) { perfScale = 0.45; resize(); }
}

function frame(now) {
  const dt = Math.min(0.05, Math.max(0, (now - lastTime) / 1000));
  lastTime = now;
  tNow += dt;
  perfSample(dt);
  Sfx.updateBgm(dt);
  if ((state.phase === 'playing' || state.phase === 'sailing') && !uiModal) update(dt);
  render();
  if (now - hudLast > 110) {
    updateHUD();
    hudLast = now;
  }
  requestAnimationFrame(frame);
}

applyInterfaceMode();
Sfx.syncButton();
const volEl = $('volSlider');
if (volEl) volEl.value = String(Math.round(Sfx.volume * 100));
syncMenuButtons();
resize();
generateWorld(0);
buildQuestList();
setupTouchControls();
updateHUD();
requestAnimationFrame(frame);

// 便于自动化验收：index.html?autostart=1 直接进入游戏
const debugParams = new URLSearchParams(location.search);
if (debugParams.has('autostart')) {
  setTimeout(startGame, 250);
}
if (debugParams.has('debug')) {
  window.__islandDebug = {
    state: () => ({
      phase: state.phase,
      x: state.player.x,
      y: state.player.y,
      island: state.currentIsland,
      islandName: (ISLANDS[state.currentIsland] || ISLANDS[0]).name,
      mode: activeInterfaceMode(),
      interfaceMode,
      touch: { x: touchInput.x, y: touchInput.y, active: touchInput.active },
      sprint: touchSprint,
      story: { ...state.story },
      dock: dock ? { x: dock.x, y: dock.y } : null,
      sites: storySites.map(s => ({ id: s.id, x: s.x, y: s.y, found: s.found })),
      enemies: enemies.length,
      hill: hill ? { x: hill.x, y: hill.y } : null
    }),
    start: startGame,
    save: saveGame,
    load: loadGame,
    clearSave,
    travel: travelTo,
    teleport: (x, y) => { state.player.x = x; state.player.y = y; },
    grant: (id, n = 1) => addItem(id, n),
    unlockAll: () => {
      state.story.blackbox = state.story.coil = state.story.battery = state.story.fuel = state.story.spark = true;
      state.visited = [true, true, true, true, true, true];
    },
    inspectSite: () => {
      const s = storySites[0];
      if (s) inspectStorySite(s);
    },
    closeStory,
    openMap,
    closeMap,
    beacon: () => beacon ? { fuel: beacon.fuel, progress: beacon.progress } : null,
    setProgress: n => { if (beacon) beacon.progress = Number(n); },
    setStory: patch => { Object.assign(state.story, patch); refreshQuests(); },
    clearEnemies: () => { enemies = []; },
    heal: () => { state.stats.health = 100; state.bleed = 0; state.sick = false; }
  };
}
