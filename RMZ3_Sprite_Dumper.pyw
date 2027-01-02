# -*- coding: utf-8 -*-
"""
RMZ3 Sprite Dumper
RMZ3 = RockMan Zero 3 (JP / US)

Dumps every sprite frame of RMZ3 as transparent-background PNGs:
200 chara entries (player / weapons / bosses / enemies / doors / effects),
object sprites, plus BG / dialog / object tile tables.
"""
import os
import sys
import shutil
import struct
import threading
import traceback
import webbrowser
import tkinter as tk
from tkinter import ttk, filedialog, messagebox

import numpy as np
from PIL import Image

# 资源目录：源码运行时 pyw 所在目录；PyInstaller 打包后是解包目录 sys._MEIPASS
RES_DIR = getattr(sys, '_MEIPASS', os.path.dirname(os.path.abspath(__file__)))

APP_NAME = 'RMZ3 Sprite Dumper'
VERSION = '1.0'

# ---- ROM 表地址（日版/美版相同）----
ANIM_TBL = 0x3B54FC      # 200 项：索引 -> 动画表（绝对指针）
META_TBL = 0x3A0AE0      # 200 项：索引 -> metasprite 表（绝对指针）
GFX_TBL = 0x3B8C8C       # 200 项：索引 -> 图形数组（相对偏移）
ENTRY_COUNT = 200

# 正式表地址（US/JP 相同）
BG_TABLE = 0x547280       # 背景/标题/过场（ColorGraphic 数组）
DIALOG_TABLE = 0x5A7EC4   # 对话框/窗口/头像/字体
OBJECT_TABLE = 0x5D78F8
OBJ_META_TABLE = 0x5C0874
# 武器调色板：ROM 里的 gWeaponPalettes（weapon.c，0x0835ED68）
# 5 套：NORMAL / THUNDER / FLAME / ICE / OMEGA，每套 16 色。
# DrawWeapon() 按 gWeaponElements[] 整表切换到 gWeaponPalIDs[] 指定的 bank。
WEAPON_PAL_BASE = 0x35ED68
WEAPON_PAL_OFFSET = {          # 元素 -> 字节偏移
    'normal': 0x00, 'thunder': 0x20, 'flame': 0x40, 'ice': 0x60, 'omega': 0x80,
}
CHIP_ELEMS = ('normal', 'thunder', 'flame', 'ice')

# 角色调色板：sZeroPalettes[9][16]（player.c，0x0835E074）
# 0 none / 1 light / 2 absorber / 3 thunder / 4 flame / 5 ice / 6 proto / 7 ultima / 8 omega
# Omega Zero（omega_zero.c）用下标 8（Player_LoadZeroPalette(NULL, 8)）
ZERO_PAL_BASE = 0x35E074

# ---- weapon 组的调色板变体（按反编译推导）----
# 随元素芯片变色：调用 SetWeaponElement(..., status.element) 且映射表为 {0,1,2,3}
#   buster.c(sBusterElements) 80/81/133~140、saber.c(gSaberElements) 88~102、
#   rod.c(sRodElement) 117~132、shield.c 108/110/111/113/115、shield_fly.c 109/112/114/116、
#   shield_sweep.c 141、rod_hit_burst.c 104、throw_blade.c 93
WEAPON_CHIP_IDX = (set(range(88, 103)) | {80, 81, 93, 104, 141} |
                   set(range(108, 117)) | set(range(117, 133)) | set(range(133, 141)))
# 固定元素（不调用 SetWeaponElement 的 EX 技能弹，属性天生固定）
WEAPON_ELEM_FIXED = {82: 'ice', 83: 'flame', 103: 'flame'}
# Omega Zero 专用：projectile/omega_zero.c 的蓄力斩用 palID 5，
# 而 omega_zero.c 用 SetWeaponElement(2, 4) 把 bank 5 设成 OMEGA
WEAPON_OMEGA_IDX = {64}
# Omega Zero 的光剑弹（projectile/omega_zero.c）用 gOmegaZeroSaberMotions：
#   CM088/089/090/091/092 三连斩/上挑/天裂斩、 CM064 蓄力斩、 CM098/099 蓄力斩二段
# 这些武器动画除了 buster/saber 的 4 种元素色外，还要多导一套 gWeaponPalettes[OMEGA]
WEAPON_OMEGA_EXTRA = {88, 89, 90, 91, 92, 98, 99}
# Omega Zero 战（boss/omega_zero.c）里 boss 用 Player_LoadZeroPalette(NULL, 8)：
#   sZeroPalettes[BODY_CHIP_OMEGA]（不写 bank 0/4，而是写在 OMEGA 专门的 bank 4 + 影子 bank 8）
# 并且直接用 Zero 本体的动作（SetSpriteAnimation MOTION(CMxxx, n)）：
#   CM000 待机 / CM003 冲刺 / CM004 空中 / CM008 炮 / CM014-16 三连斩 / CM017 上挑
#   CM018 天裂斩（十裂阵）/ CM020 蓄力 / CM025 空中斩 / CM026 空中翻滚 / CM050 眩晕
# （CM063_OMEGA_ZERO 自己的 6 段在 63_omega_zero，不受此列影响）
# 这些动作除普通 Zero 的 none 色板外，多导一套 omega 色板（子目录 omega）
OMEGA_ZERO_ZERO_MOTIONS = {0, 3, 4, 8, 14, 15, 16, 17, 18, 20, 25, 26, 50}
# 反编译 dump 明确用 Zero 本体调色板（zero.gbapal）的组
WEAPON_ZERO_IDX = {142}


def weapon_variants(idx):
    """返回 [(子目录名 or None, ('weapon', elem) 或 ('zero', chip))]"""
    if idx in WEAPON_OMEGA_IDX:
        return [('omega', ('weapon', 'omega'))]
    if idx in WEAPON_ZERO_IDX:
        return [(None, ('zero', 0))]
    if idx in WEAPON_ELEM_FIXED:
        return [(None, ('weapon', WEAPON_ELEM_FIXED[idx]))]
    if idx in WEAPON_CHIP_IDX:
        if idx in WEAPON_OMEGA_EXTRA:
            return [(e, ('weapon', e)) for e in CHIP_ELEMS + ('omega',)]
        return [(e, ('weapon', e)) for e in CHIP_ELEMS]
    return [(e, ('weapon', e)) for e in CHIP_ELEMS]
   # object metasprite table (254)
OBJ_ANIM_TABLE = 0x5D2D48   # object animation table（sprite.ts: 0x085d2d48）
BG_MAP_TABLE = 0x5222A0   # 背景/菜单的图块映射表（tilemap，相对偏移）   # 物件/机关/道具

# ---- 舞台（关卡）图块集 ----
# gStageTilesetOffsets -> 每个场景一组 ColorGraphic（tile 0 进 tileset[0]，tile 512 进 tileset[1]）
# 舞台背景层（BG_MAP_TABLE 43~98 / 106~108）的图块都来自这里的图块集，不是 BG_TABLE。
STAGE_TILESET_ADDRS = (
    ('snow', [0x007044FC, 0x00704510, 0x00704524, 0x00704538, 0x0070454C,
              0x00704560, 0x00704574, 0x00704588, 0x0070459C]),
    ('volcano', [0x00721768, 0x0072177C, 0x00721790, 0x007217A4,
                 0x007217B8, 0x007217CC, 0x007217E0]),
    ('waterside', [0x00736538, 0x0073654C, 0x00736560, 0x00736574,
                   0x00736588, 0x0073659C, 0x007365B0]),
    ('factory', [0x00744C34, 0x00744C48, 0x00744C5C, 0x00744C70, 0x00744C84]),
    ('ruin', [0x00756C84, 0x00756C98, 0x00756CAC, 0x00756CC0]),
    ('missile', [0x00761798, 0x007617AC, 0x007617C0, 0x007617D4,
                 0x007617E8, 0x007617FC, 0x00761810]),
    ('desert', [0x0076D6F8, 0x0076D70C, 0x0076D720, 0x0076D734]),
    ('forest', [0x00775454, 0x00775468, 0x0077547C, 0x00775490]),
    ('antarctic', [0x0077EADC, 0x0077EAF0, 0x0077EB04, 0x0077EB18, 0x0077EB2C]),
    ('area_x2', [0x007895A8, 0x007895BC, 0x007895D0, 0x007895E4]),
    ('plant', [0x00791468, 0x0079147C, 0x00791490, 0x007914A4, 0x007914B8]),
    ('elevator', [0x007A2E2C, 0x007A2E40, 0x007A2E54, 0x007A2E68, 0x007A2E7C]),
    ('sub_arcadia', [0x007AF1E4, 0x007AF1F8, 0x007AF20C, 0x007AF220]),
    ('weil_labo', [0x007B771C, 0x007B7730, 0x007B7744, 0x007B7758,
                   0x007B776C, 0x007B7780, 0x007B7794]),
    ('resistance_base', [0x007C6F30, 0x007C6F44, 0x007C6F58, 0x007C6F6C,
                         0x007C6F80, 0x007C6F94]),
)

# 舞台背景层的 tilemap -> 场景（按 constants/bg.h 与各 stage/*/map_def.c 对应）
STAGE_BG_STAGE = {}
for _a, _b, _s in ((40, 42, 'snow'), (43, 46, 'waterside'), (47, 54, 'volcano'), (55, 55, 'ruin'),
                   (56, 57, 'waterside'), (58, 60, 'resistance_base'), (61, 62, 'desert'),
                   (63, 65, 'antarctic'), (66, 66, 'area_x2'), (67, 71, 'waterside'),
                   (72, 76, 'weil_labo'), (77, 78, 'snow'), (79, 80, 'plant'),
                   (81, 89, 'missile'), (90, 98, 'elevator'), (106, 108, 'forest')):
    for _k in range(_a, _b + 1):
        STAGE_BG_STAGE[_k] = _s

STAGE_BG_NAMES = {
    40: 'BG_SPACECRAFT_OUTSIDE_40', 41: 'BG_SPACECRAFT_SNOWFALL_41', 42: 'BG_SPACECRAFT_OMEGA_42',
    43: 'BG_OCEAN_43', 44: 'BG_OCEAN_44', 45: 'BG_OCEAN_45', 46: 'BG_OCEAN_46',
    47: 'BG_VOLCANO_47', 48: 'BG_VOLCANO_48', 49: 'BG_VOLCANO_49', 50: 'BG_VOLCANO_50',
    51: 'BG_VOLCANO_51', 52: 'BG_VOLCANO_52', 53: 'BG_VOLCANO_53', 54: 'BG_VOLCANO_54',
    55: 'BG_OLD_RESIDENTIAL_55', 56: 'BG_OCEAN_56', 57: 'BG_OCEAN_57',
    58: 'BG_RESISTANCE_BASE_58', 59: 'BG_RESISTANCE_BASE_59', 60: 'BG_RESISTANCE_BASE_60',
    61: 'BG_TWILIGHT_DESERT_61', 62: 'BG_TWILIGHT_DESERT_62',
    63: 'BG_ICE_BASE_63', 64: 'BG_ICE_BASE_64', 65: 'BG_ICE_BASE_65',
    66: 'BG_AREA_X2_66',
    67: 'BG_SUNKEN_LIBRARY_67', 68: 'BG_SUNKEN_LIBRARY_68', 69: 'BG_SUNKEN_LIBRARY_69',
    70: 'BG_SUNKEN_LIBRARY_70', 71: 'BG_SUNKEN_LIBRARY_71',
    72: 'BG_WEIL_LABO_72', 73: 'BG_WEIL_LABO_73', 74: 'BG_WEIL_LABO_74',
    75: 'BG_WEIL_LABO_75', 76: 'BG_WEIL_LABO_76',
    77: 'BG_SNOWY_PLAINS_77', 78: 'BG_SNOWY_PLAINS_78',
    79: 'BG_ENERGY_FACILITY_79', 80: 'BG_ENERGY_FACILITY_80',
    81: 'BG_MISSILE_FACTORY_81', 82: 'BG_MISSILE_FACTORY_82', 83: 'BG_MISSILE_FACTORY_83',
    84: 'BG_MISSILE_FACTORY_84', 85: 'BG_MISSILE_FACTORY_85', 86: 'BG_MISSILE_FACTORY_86',
    87: 'BG_MISSILE_FACTORY_87', 88: 'BG_MISSILE_FACTORY_88', 89: 'BG_MISSILE_FACTORY_89',
    90: 'BG_GIANT_ELEVATOR_90', 91: 'BG_GIANT_ELEVATOR_91', 92: 'BG_GIANT_ELEVATOR_92',
    93: 'BG_GIANT_ELEVATOR_93', 94: 'BG_GIANT_ELEVATOR_94', 95: 'BG_GIANT_ELEVATOR_95',
    96: 'BG_GIANT_ELEVATOR_96', 97: 'BG_GIANT_ELEVATOR_97', 98: 'BG_GIANT_ELEVATOR_98',
    106: 'BG_ANATRE_FOREST_106', 107: 'BG_ANATRE_FOREST_107', 108: 'BG_ANATRE_FOREST_108',
}

LABELS_BG = {'000': 'gGraphic_Capcom', '001': 'gGraphic_Inti', '002': 'gGraphic_TitleScreen', '003': 'gGraphic_TitleZero', '004': 'gGraphic_TitleCiel', '005': 'BG_TITLE_PRESS_START', '006': 'BG_MINIGAME_SELECT', '007': 'BG_MENU_FRAME', '008': 'BG_TITLE_SCREEN_LOGO', '010': 'gGraphic_HUD', '011': 'gGraphic_MissionStart', '012': 'gGraphic_MissionFailed', '017': 'gGraphic_Unk17', '018': 'gGraphic_LogoDemo', '021': 'gGraphic_ExSkillMenu', '022': 'gGraphic_MiscMenu', '023': 'gGraphic_ElfMenu', '024': 'gGraphic_Zero3D', '033': 'gGraphics_ElfCat', '039': 'gGraphic_Unk39', '040': 'gGraphics_CyberElfTab', '043': 'gGraphic_CodeName', '100': 'BG_RESULT', '101': 'BG_SECRET_DISK', '102': 'gGraphic_GameOverString', '103': 'BG_GAMEOVER_KATAKANA', '113': 'gGraphic_CsOmegaShip', '128': 'gGraphic_MinigameCiel', '129': 'BG_MINIGAME_CIEL_BG', '130': 'gGraphic_OpeningAnim1', '131': 'gGraphic_OpeningAnim2'}
LABELS_DIALOG = {'000': 'MsgBox0', '001': 'Dummy1', '002': 'MugshotZero', '003': 'MugshotBlazin', '004': 'MugshotChildre', '005': 'MugshotHellbat', '006': 'MugshotDeathtanz', '007': 'MugshotCubit', '008': 'MugshotGlacierle', '009': 'MugshotVolteel', '010': 'MugshotTretista', '011': 'MugshotBlazinHuman', '012': 'MugshotChildreHuman', '013': 'MugshotHellbatHuman', '014': 'MugshotDeathtanzHuman', '015': 'MugshotCubitHuman', '016': 'MugshotGlacierleHuman', '017': 'MugshotVolteelHuman', '018': 'MugshotTretistaHuman', '019': 'MugshotAnubis', '020': 'MugshotHanumachine', '021': 'MugshotBlizzack', '022': 'MugshotHarpuia', '023': 'MugshotLeviathan', '024': 'MugshotFefnir', '025': 'MugshotPhantom', '026': 'MugshotX', '027': 'MugshotCopyX', '028': 'MugshotMotherElf', '029': 'MugshotWeil', '030': 'MugshotOmegaWhite', '031': 'MugshotOmegaGold', '032': 'MugshotCiel', '033': 'MugshotCerveau', '034': 'MugshotAlouette', '035': 'MugshotAndrew', '036': 'MugshotHibou', '037': 'MugshotRocinolle', '038': 'MugshotPerroquiet', '039': 'MugshotMenart', '040': 'MugshotDoigt', '041': 'MugshotWeilMonitor', '042': 'MugshotAutruche', '043': 'MugshotPic', '044': 'MugshotHirondelle', '045': 'MugshotFaucon', '046': 'MugshotKiss', '047': 'MugshotBrain', '048': 'MugshotJoan', '049': 'MugshotRouge', '050': 'MugshotSoundOnly', '051': 'MugshotCrea', '052': 'MugshotPrea', '053': 'MugshotSoundOnly2', '054': 'MugshotColbor', '055': 'MugshotCopyXArmor', '056': 'MugshotCielBlur', '058': 'MsgBox1', '059': 'MsgBox2', '060': 'MsgBox3', '061': 'MsgBox4', '062': 'MsgBox5', '063': 'MsgBox6', '064': 'MsgBox7', '065': 'MsgBox8'}
LABELS_OBJECT = {'000': 'CommonEffect', '001': 'Object1', '002': 'Lemon', '003': 'EmotionBubble', '004': 'ShotCounter', '005': 'Gravel', '006': 'EnemyBatring', '007': 'EnemyGrandCannon', '008': 'EnemyPillarCannon', '009': 'OmegaWhiteHand', '010': 'OmegaWhiteRing', '011': 'OmegaWhiteRecover', '012': 'OmegaWhiteRubble', '013': 'EnemyShrimpolin', '014': 'MenuChipIcon', '015': 'MenuMainMenu', '016': 'EnemyIcebonIcebon', '017': 'EnemyIcebonIce', '018': 'Door2dBlue', '019': 'EnemyPantheonHunter', '020': 'EnemyPantheonGuardian', '021': 'EnemyTopGabyoall', '022': 'EnemyFlopper', '023': 'EnemyGyroCannon', '024': 'EnemySharksealX', '025': 'EnemyLamplort', '026': 'ElementEffectThunder', '027': 'ElementEffectFlame', '028': 'ElementEffectIce', '029': 'EnemyLemmingles', '030': 'EnemyLemminglesNest', '031': 'VolcanoBomb', '032': 'Object32', '033': 'FefnirFireball', '034': 'EnemyCarryarm', '035': 'ContainerContainer', '036': 'Childre36', '037': 'ChildreEarShot', '038': 'Childre38', '039': 'EnemyPantheonAqua', '040': 'EnemySnakecord', '041': 'Hammer', '042': 'EnemyPurpleNerple', '043': 'WormerBody', '044': 'WormerRockDrone', '045': 'MinigamePhantomMine', '046': 'EnemyVolcaire', '047': 'EnemyTileCannon', '048': 'BabyElf48', '049': 'BabyElf49', '050': 'BabyElf50', '051': 'BabyElf51', '052': 'BabyElf52', '053': 'EnemyShelluno', '054': 'DeathtanzRock', '055': 'DeathtanzProjectile', '056': 'EnemyHeavyCannon', '057': 'VolcanoGeyser', '058': 'VolcanoGeyserPlatform', '059': 'VolcanoLavaRiverPlatform', '060': 'ExlifeIndicator', '061': 'Object61', '062': 'EnemyBeetank', '063': 'EnemySwordy', '064': 'Iceball', '065': 'EnemyPuffyBody', '066': 'EnemyPuffyBubble', '067': 'EnemyCrossbyne', '068': 'OldResidentialFallRock', '069': 'ExSkillIcon', '070': 'BeeServer', '071': 'EnemyMellnet', '072': 'Object72', '073': 'AnubisRod', '074': 'AnubisSand', '075': 'AnubisCoffin', '076': 'EnemyPantheonZombie', '077': 'PantheonAquaModBody', '078': 'PantheonAquaModProjectile', '079': 'PantheonAquaModRock', '080': 'Object80', '081': 'MotherElf81', '082': 'MenuElfMenu', '083': 'MenuElfMenuIcon', '084': 'LocomoIfBody', '085': 'LocomoIfPlatform', '086': 'LocomoIfFlame', '087': 'LocomoIfChill', '088': 'LocomoIfIce', '089': 'GlacierleHand', '090': 'GlacierleIcicle', '091': 'CopyXFireShot', '092': 'CopyXElecShot', '093': 'CopyXNormalShot', '094': 'CopyXSlidingSpark', '095': 'CopyXChargeEffect', '096': 'CopyXReflectLaser', '097': 'CopyX97', '098': 'BlizzackIce', '099': 'BlizzackChill', '100': 'BlizzackShoulder', '101': 'Omega1wSword', '102': 'EnemyEyeCannon', '103': 'EnemyGallisni', '104': 'EnemyCapsuleCannon', '105': 'EnemyPantheonBomber', '106': 'HanumachineObj', '107': 'EnemyMothjiro', '108': 'SubArcadiaPlatform', '109': 'EnemyPantheonBase', '110': 'EnemyCarrybeeG', '111': 'Rocket', '112': 'AnatreCube', '113': 'EnemyGeneratorCannon', '114': 'EnemyKeaton', '115': 'ResistanceBaseElevatorDefault', '116': 'Deathlock', '117': 'EnemyClaveker', '118': 'LeverSwitchRed', '119': 'EnemySeimeran', '120': 'Door2dGrayHorizontal', '121': 'EnemyTurtloidS', '122': 'Door2dGrayVertical', '123': 'Teleportal', '124': 'AreaX2Platform', '125': 'WeilLaboPlatform', '126': 'EnemyPetatria', '127': 'DisabledDisk', '128': 'Object128', '129': 'Subtank2', '130': 'PrologueMob', '131': 'PrologueCutsceneMob', '132': 'PrologueCutsceneZero', '133': 'PrologueCutsceneCiel', '134': 'PhantomNinjaStar', '135': 'Phantom135', '136': 'PhantomMakibishi', '137': 'ResistanceBaseElevatorWood', '138': 'ResistanceBaseElevatorMmx', '139': 'EnergyFacilityBtn', '140': 'ResistanceMob', '141': 'Dummy141', '142': 'EnemyShotloid', '143': 'Dummy143', '144': 'ResistanceBaseCielComp0', '145': 'ResistanceBaseCielComp1', '146': 'ResistanceBaseCielComp2', '147': 'ResistanceBaseCielComp3', '148': 'ResistanceBaseCielComp4', '149': 'LogoMegaman', '150': 'LogoZ', '151': 'MissilePlatform', '152': 'MotherElf152', '153': 'VolcanoCoffin', '154': 'GiantElevatorPier', '155': 'GiantElevatorPlatform', '156': 'Object156', '157': 'Smoke157', '158': 'MinigameZero', '159': 'MinigameCopyX', '160': 'MinigamePhantomIcon', '161': 'MinigameHarpuia', '162': 'ResistanceBasePaintingMmbn', '163': 'ResistanceBaseGraffitiZero1', '164': 'ResistanceBaseGraffitiCiel', '165': 'ResistanceBaseGraffitiZero2', '166': 'ResistanceBasePaintingCiel', '167': 'LifeEnergyDefault', '168': 'LifeEnergyX', '169': 'LifeEnergyTank', '170': 'EcrystalDefault', '171': 'EcrystalBall', '172': 'EcrystalGreen', '173': 'ExlifeDefault', '174': 'ExlifeBlue', '175': 'ExlifeGreen', '176': 'ResultDiskDefault', '177': 'ResultDiskBlue', '178': 'ResultDiskRed', '179': 'Object179', '180': 'OceanChildreShip', '181': 'OceanSeaLevelButton', '182': 'Ocean182', '183': 'OceanChildreShipSonicWave', '184': 'X', '185': 'OmegaZxFloatingRock', '186': 'Object186', '187': 'ResistanceAlouette', '188': 'ResistanceKiss', '189': 'ResistanceFaucon', '190': 'ResistanceHirondelle', '191': 'ResistanceAutruche', '192': 'ResistanceRocinolle', '193': 'ResistanceDoigt', '194': 'ResistanceCerveau', '195': 'ResistanceHibou', '196': 'ResistanceAndrew', '197': 'ResistanceMenart', '198': 'ResistancePerroquiet', '199': 'ResistancePic', '200': 'Smoke', '201': 'ResistanceOperator', '202': 'ResistanceBase202', '203': 'Iceblock', '204': 'ResistanceBase204', '205': 'MissionMugshotFirst4', '206': 'MissionMugshotMiddle4', '207': 'MissionMugshotDone', '208': 'MissionMugshotLater4', '209': 'Number', '210': 'LeverSwitchYellow', '211': 'MenuBorder', '212': 'EnemyPantheonFist', '213': 'EnemyCattatank', '214': 'EnemySpearook', '215': 'Object215', '216': 'ResistanceBaseCat216', '217': 'ResistanceBaseCat217', '218': 'ResistanceBaseSeagull', '219': 'EnemyShellcrawler', '220': 'EnemyCannonHopper', '221': 'EnemyMettaur', '222': 'StructuralSteel', '223': 'LightSwitch', '224': 'Rubble', '225': 'OmegaWhiteBody', '226': 'ContainerCrashed0', '227': 'ContainerCrashed1', '228': 'ContainerCrashed2', '229': 'Subtank', '230': 'ResistanceBaseFlyingFish', '231': 'ResistanceBasePlant', '232': 'CielMinigame232', '233': 'CielMinigame233', '234': 'CielMinigame234', '235': 'Object235', '236': 'Spark', '237': 'Rock237', '238': 'Object238', '239': 'FishAngelFish', '240': 'FishSeaBream', '241': 'FishCrab', '242': 'FishSchool', '243': 'Object243', '244': 'CopyXMinigameSlot', '245': 'BossHumanHellbat', '246': 'BossHumanChildre', '247': 'BossHumanBlazin', '248': 'BossHumanDeathtanz', '249': 'BossHumanGlacierle', '250': 'BossHumanCubit', '251': 'BossHumanTretista', '252': 'BossHumanVolteel', '253': 'Object253'}

PAL_OFF = 0x61E6F4
PAL_OFFSETS = {'BZ3J': 0x61E208}


NAMES = [
    'zero_idle', 'zero_dying', 'zero_run', 'zero_dash', 'zero_air', 'zero_wall',
    'zero_wall_jump', 'zero_ladder', 'zero_buster_buster', 'zero_buster_run', 'zero_buster_dash', 'zero_buster_air',
    'zero_buster_wall', 'zero_buster_ladder', 'zero_saber_triple_slash_1', 'zero_saber_triple_slash_2', 'zero_saber_triple_slash_3', 'zero_saber_slash_up',
    'zero_saber_split_heaven', 'zero_saber_throw_blade', 'zero_saber_charge', 'zero_saber_run_1', 'zero_saber_run_2', 'zero_saber_dash',
    'zero_saber_gale', 'zero_saber_air', 'zero_saber_air_rolling', 'zero_saber_smash', 'zero_saber_wall', 'zero_saber_ladder',
    'zero_rod_rod', 'zero_rod_up', 'zero_rod_down', 'zero_rod_air', 'zero_rod_up_air', 'zero_rod_down_air',
    'zero_rod_wall', 'zero_rod_ladder', 'zero_idle', 'zero_idle', 'zero_shield_shield', 'zero_shield_throw',
    'zero_shield_walk', 'zero_shield_air', 'zero_shield_throw_air', 'zero_shield_wall', 'zero_shield_throw_wall', 'zero_shield_ladder',
    'zero_shield_throw_ladder', 'zero_stun_49', 'zero_stun_50', 'zero_unk_51', 'zero_teleport_start', 'zero_teleport_end',
    'zero_door', 'zero_rod_charge', 'zero_rod_charge_up', 'zero_rod_charge_down', 'zero_rod_charge_air', 'zero_rod_charge_up_air',
    'zero_rod_charge_down_air', 'zero_rod_charge_wall', 'zero_rod_charge_ladder', 'omega_zero', 'weapon_charge_saber_64', 'zero_idle',
    'zero_idle', 'zero_idle', 'zero_idle', 'zero_idle', 'zero_idle', 'zero_idle',
    'zero_idle', 'zero_idle', 'zero_idle', 'zero_idle', 'zero_idle', 'zero_idle',
    'zero_idle', 'zero_idle', 'weapon_semi_buster', 'weapon_burst_shot_bullet', 'weapon_blizz_arrow', 'weapon_burst_shot_firework',
    'zero_idle', 'zero_idle', 'zero_idle', 'zero_idle', 'weapon_triple_slash_1', 'weapon_triple_slash_2',
    'weapon_triple_slash_3', 'weapon_slash_up', 'weapon_split_heaven', 'weapon_throw_blade', 'weapon_charge_saber_94', 'weapon_saber_walk',
    'weapon_saber_dash', 'weapon_gale_attack', 'weapon_saber_98', 'weapon_saber_99', 'weapon_saber_smash', 'weapon_charge_saber_air_101',
    'weapon_saber_102', 'weapon_soul_launchar_flame', 'weapon_unk_104', 'zero_idle', 'zero_idle', 'zero_idle',
    'weapon_unk_108', 'weapon_unk_109', 'weapon_unk_110', 'weapon_unk_111', 'weapon_unk_112', 'weapon_unk_113',
    'weapon_unk_114', 'weapon_unk_115', 'weapon_unk_116', 'weapon_unk_117', 'weapon_unk_118', 'weapon_unk_119',
    'weapon_unk_120', 'weapon_unk_121', 'weapon_unk_122', 'weapon_unk_123', 'weapon_unk_124', 'weapon_unk_125',
    'weapon_unk_126', 'weapon_unk_127', 'weapon_unk_128', 'weapon_unk_129', 'weapon_unk_130', 'weapon_unk_131',
    'weapon_unk_132', 'weapon_lemon', 'weapon_unk_86', 'weapon_unk_87', 'weapon_unk_88', 'weapon_unk_89',
    'weapon_unk_8a', 'weapon_unk_8b', 'weapon_unk_8c', 'weapon_unk_8d', 'weapon_unk_8e', 'zero_idle',
    'cyberelf_nurse', 'cyberelf_animal', 'cyberelf_hacker', 'cyberelf_particle', 'cyberelf_nurse', 'cyberelf_nurse',
    'cyberelf_nurse', 'cyberelf_nurse', 'cyberelf_nurse', 'cyberelf_nurse', 'cyberelf_nurse', 'cyberelf_nurse',
    'cyberelf_nurse', 'cyberelf_nurse', 'cyberelf_nurse', 'cyberelf_nurse', 'megamilpa', 'fefnir',
    'blazin_blazin', 'blazin_projectile', 'childre', 'volteel_volteel', 'volteel_tail', 'deathtanz',
    'hellbat_hellbat', 'hellbat_laser', 'hellbat_bat', 'tretista_tretista', 'tretista_hell_bouncer', 'tretista_projectile',
    'tretista_laser_claw', 'anubis', 'cubit_cubit', 'cubit_flame', 'glacierle', 'copy_x',
    'blizzack', 'hanumachine', 'omega_zx_omega_zx', 'omega_zx_eye_glow', 'omega_zx_exceed_buster', 'omega_zx_binding_ball',
    'omega_zx_spark_chaser', 'omega_zx_triple_laser', 'phantom', 'leviathan', 'harpuia', 'aztec_falcon',
    'old_residential_door', 'resistance_base_door', 'ciel', 'unk_195', 'zero_walk', 'weil',
    'cyberspace_door', 'boss_explosion',
]

# 输出子目录归类（index -> 相对路径，照反编译 sprites/chara 与 sprites/object 的目录名）：
# 例：0 -> zero/idle，14 -> zero/saber/triple_slash/1，64 -> weapon/charge_saber_64，
#     144 -> cyberelf/nurse；6 -> enemy/batring，139 -> energy_facility_btn，225 -> omega_white/body
CHARA_GROUP = {
    0: 'zero/idle', 1: 'zero/dying', 2: 'zero/run',
    3: 'zero/dash', 4: 'zero/air', 5: 'zero/wall',
    6: 'zero/wall_jump', 7: 'zero/ladder', 8: 'zero/buster/buster',
    9: 'zero/buster/run', 10: 'zero/buster/dash', 11: 'zero/buster/air',
    12: 'zero/buster/wall', 13: 'zero/buster/ladder', 14: 'zero/saber/triple_slash/1',
    15: 'zero/saber/triple_slash/2', 16: 'zero/saber/triple_slash/3', 17: 'zero/saber/slash_up',
    18: 'zero/saber/split_heaven', 19: 'zero/saber/throw_blade', 20: 'zero/saber/charge',
    21: 'zero/saber/run/1', 22: 'zero/saber/run/2', 23: 'zero/saber/dash',
    24: 'zero/saber/gale', 25: 'zero/saber/air', 26: 'zero/saber/air_rolling',
    27: 'zero/saber/smash', 28: 'zero/saber/wall', 29: 'zero/saber/ladder',
    30: 'zero/rod/rod', 31: 'zero/rod/up', 32: 'zero/rod/down',
    33: 'zero/rod/air', 34: 'zero/rod/up_air', 35: 'zero/rod/down_air',
    36: 'zero/rod/wall', 37: 'zero/rod/ladder', 38: 'zero/idle',
    39: 'zero/idle', 40: 'zero/shield/shield', 41: 'zero/shield/throw',
    42: 'zero/shield/walk', 43: 'zero/shield/air', 44: 'zero/shield/throw_air',
    45: 'zero/shield/wall', 46: 'zero/shield/throw_wall', 47: 'zero/shield/ladder',
    48: 'zero/shield/throw_ladder', 49: 'zero/stun/49', 50: 'zero/stun/50',
    51: 'zero/unk_51', 52: 'zero/teleport/start', 53: 'zero/teleport/end',
    54: 'zero/door', 55: 'zero/rod/charge', 56: 'zero/rod/charge_up',
    57: 'zero/rod/charge_down', 58: 'zero/rod/charge_air', 59: 'zero/rod/charge_up_air',
    60: 'zero/rod/charge_down_air', 61: 'zero/rod/charge_wall', 62: 'zero/rod/charge_ladder',
    63: 'omega_zero', 64: 'weapon/charge_saber_64', 65: 'zero/idle',
    66: 'zero/idle', 67: 'zero/idle', 68: 'zero/idle',
    69: 'zero/idle', 70: 'zero/idle', 71: 'zero/idle',
    72: 'zero/idle', 73: 'zero/idle', 74: 'zero/idle',
    75: 'zero/idle', 76: 'zero/idle', 77: 'zero/idle',
    78: 'zero/idle', 79: 'zero/idle', 80: 'weapon/semi_buster',
    81: 'weapon/burst_shot/bullet', 82: 'weapon/blizz_arrow', 83: 'weapon/burst_shot/firework',
    84: 'zero/idle', 85: 'zero/idle', 86: 'zero/idle',
    87: 'zero/idle', 88: 'weapon/triple_slash_1', 89: 'weapon/triple_slash_2',
    90: 'weapon/triple_slash_3', 91: 'weapon/slash_up', 92: 'weapon/split_heaven',
    93: 'weapon/throw_blade', 94: 'weapon/charge_saber_94', 95: 'weapon/saber_walk',
    96: 'weapon/saber_dash', 97: 'weapon/gale_attack', 98: 'weapon/saber_98',
    99: 'weapon/saber_99', 100: 'weapon/saber_smash', 101: 'weapon/charge_saber_air_101',
    102: 'weapon/saber_102', 103: 'weapon/soul_launchar_flame', 104: 'weapon/unk_104',
    105: 'zero/idle', 106: 'zero/idle', 107: 'zero/idle',
    108: 'weapon/unk_108', 109: 'weapon/unk_109', 110: 'weapon/unk_110',
    111: 'weapon/unk_111', 112: 'weapon/unk_112', 113: 'weapon/unk_113',
    114: 'weapon/unk_114', 115: 'weapon/unk_115', 116: 'weapon/unk_116',
    117: 'weapon/unk_117', 118: 'weapon/unk_118', 119: 'weapon/unk_119',
    120: 'weapon/unk_120', 121: 'weapon/unk_121', 122: 'weapon/unk_122',
    123: 'weapon/unk_123', 124: 'weapon/unk_124', 125: 'weapon/unk_125',
    126: 'weapon/unk_126', 127: 'weapon/unk_127', 128: 'weapon/unk_128',
    129: 'weapon/unk_129', 130: 'weapon/unk_130', 131: 'weapon/unk_131',
    132: 'weapon/unk_132', 133: 'weapon/lemon', 134: 'weapon/unk_86',
    135: 'weapon/unk_87', 136: 'weapon/unk_88', 137: 'weapon/unk_89',
    138: 'weapon/unk_8a', 139: 'weapon/unk_8b', 140: 'weapon/unk_8c',
    141: 'weapon/unk_8d', 142: 'weapon/unk_8e', 143: 'zero/idle',
    144: 'cyberelf/nurse', 145: 'cyberelf/animal', 146: 'cyberelf/hacker',
    147: 'cyberelf/particle', 148: 'cyberelf/nurse', 149: 'cyberelf/nurse',
    150: 'cyberelf/nurse', 151: 'cyberelf/nurse', 152: 'cyberelf/nurse',
    153: 'cyberelf/nurse', 154: 'cyberelf/nurse', 155: 'cyberelf/nurse',
    156: 'cyberelf/nurse', 157: 'cyberelf/nurse', 158: 'cyberelf/nurse',
    159: 'cyberelf/nurse', 160: 'megamilpa', 161: 'fefnir',
    162: 'blazin/blazin', 163: 'blazin/projectile', 164: 'childre',
    165: 'volteel/volteel', 166: 'volteel/tail', 167: 'deathtanz',
    168: 'hellbat/hellbat', 169: 'hellbat/laser', 170: 'hellbat/bat',
    171: 'tretista/tretista', 172: 'tretista/hell_bouncer', 173: 'tretista/projectile',
    174: 'tretista/laser_claw', 175: 'anubis', 176: 'cubit/cubit',
    177: 'cubit/flame', 178: 'glacierle', 179: 'copy_x',
    180: 'blizzack', 181: 'hanumachine', 182: 'omega_zx/omega_zx',
    183: 'omega_zx/eye_glow', 184: 'omega_zx/exceed_buster', 185: 'omega_zx/binding_ball',
    186: 'omega_zx/spark_chaser', 187: 'omega_zx/triple_laser', 188: 'phantom',
    189: 'leviathan', 190: 'harpuia', 191: 'aztec_falcon',
    192: 'old_residential_door', 193: 'resistance_base_door', 194: 'ciel',
    195: 'unk_195', 196: 'zero/walk', 197: 'weil',
    198: 'cyberspace_door', 199: 'boss_explosion',
}

OBJECT_GROUP = {
    0: 'effects', 1: '1', 2: 'lemon',
    3: 'emotion_bubble', 4: 'enemy/shotcounter', 5: 'gravel',
    6: 'enemy/batring', 7: 'enemy/grand_cannon', 8: 'enemy/pillar_cannon',
    9: 'omega_white/hand', 10: 'omega_white/ring', 11: 'omega_white/recover',
    12: 'omega_white/rubble', 13: 'enemy/shrimpolin', 14: 'menu/chip_icon',
    15: 'menu/main_menu', 16: 'enemy/icebon/icebon', 17: 'enemy/icebon/ice',
    18: 'door_2d/blue', 19: 'enemy/pantheon_hunter', 20: 'enemy/pantheon_guardian',
    21: 'enemy/top_gabyoall', 22: 'enemy/flopper', 23: 'enemy/gyro_cannon',
    24: 'enemy/sharkseal_x', 25: 'enemy/lamplort', 26: 'element_effect/thunder',
    27: 'element_effect/flame', 28: 'element_effect/ice', 29: 'enemy/lemmingles',
    30: 'enemy/lemmingles_nest', 31: 'volcano/bomb', 32: '32',
    33: 'fefnir_fireball', 34: 'enemy/carryarm', 35: 'container/container',
    36: 'childre/36', 37: 'childre/ear_shot', 38: 'childre/38',
    39: 'enemy/pantheon_aqua', 40: 'enemy/snakecord', 41: 'hammer',
    42: 'enemy/purple_nerple', 43: 'wormer/body', 44: 'wormer/rock_drone',
    45: 'minigame/phantom/mine', 46: 'enemy/volcaire', 47: 'enemy/tile_cannon',
    48: 'baby_elf/48', 49: 'baby_elf/49', 50: 'baby_elf/50',
    51: 'baby_elf/51', 52: 'baby_elf/52', 53: 'enemy/shelluno',
    54: 'deathtanz/rock', 55: 'deathtanz/projectile', 56: 'enemy/heavy_cannon',
    57: 'volcano/geyser', 58: 'volcano/geyser_platform', 59: 'volcano/lava_river_platform',
    60: 'exlife_indicator', 61: '61', 62: 'enemy/beetank',
    63: 'enemy/swordy', 64: 'iceball', 65: 'enemy/puffy/body',
    66: 'enemy/puffy/bubble', 67: 'enemy/crossbyne', 68: 'old_residential/fall_rock',
    69: 'menu/exskill_icon', 70: 'bee_server', 71: 'enemy/mellnet',
    72: '72', 73: 'anubis/rod', 74: 'anubis/sand',
    75: 'anubis/coffin', 76: 'enemy/pantheon_zombie', 77: 'pantheon_aqua_mod/body',
    78: 'pantheon_aqua_mod/projectile', 79: 'pantheon_aqua_mod/rock', 80: '80',
    81: 'mother_elf/81', 82: 'menu/elf_menu', 83: 'menu/elf_menu_icon',
    84: 'locomo_if/body', 85: 'locomo_if/platform', 86: 'locomo_if/flame',
    87: 'locomo_if/chill', 88: 'locomo_if/ice', 89: 'glacierle/hand',
    90: 'glacierle/icicle', 91: 'copy_x/fire_shot', 92: 'copy_x/elec_shot',
    93: 'copy_x/normal_shot', 94: 'copy_x/sliding_spark', 95: 'copy_x/charge_effect',
    96: 'copy_x/reflect_laser', 97: 'copy_x/97', 98: 'blizzack/ice',
    99: 'blizzack/chill', 100: 'blizzack/shoulder', 101: 'omega_white/sword',
    102: 'enemy/eye_cannon', 103: 'enemy/gallisni', 104: 'enemy/capsule_cannon',
    105: 'enemy/pantheon_bomber', 106: 'hanumachine_obj', 107: 'enemy/mothjiro',
    108: 'sub_arcadia_platform', 109: 'enemy/pantheon_base', 110: 'enemy/carrybee_g',
    111: 'rocket', 112: 'anatre_cube', 113: 'enemy/generator_cannon',
    114: 'enemy/keaton', 115: 'resistance_base/elevator/default', 116: 'enemy/deathlock',
    117: 'enemy/claveker', 118: 'lever_switch/red', 119: 'enemy/seimeran',
    120: 'door_2d/gray/horizontal', 121: 'enemy/turtloid_s', 122: 'door_2d/gray/vertical',
    123: 'teleportal', 124: 'area_x2_platform', 125: 'weil_labo_platform',
    126: 'enemy/petatria', 127: 'disabled_disk', 128: '128',
    129: 'subtank2', 130: 'prologue/mob', 131: 'prologue/cutscene_mob',
    132: 'prologue/cutscene_zero', 133: 'prologue/cutscene_ciel', 134: 'phantom/ninja_star',
    135: 'phantom/135', 136: 'phantom/makibishi', 137: 'resistance_base/elevator/wood',
    138: 'resistance_base/elevator/mmx', 139: 'energy_facility_btn', 140: 'resistance/mob',
    141: 'effects', 142: 'enemy/shotloid', 143: '143',
    144: 'resistance_base/ciel_comp/0', 145: 'resistance_base/ciel_comp/1', 146: 'resistance_base/ciel_comp/2',
    147: 'resistance_base/ciel_comp/3', 148: 'resistance_base/ciel_comp/4', 149: 'logo/megaman',
    150: 'logo/z', 151: 'missile_platform', 152: 'mother_elf/152',
    153: 'volcano/coffin', 154: 'giant_elevator_pier', 155: 'giant_elevator_platform',
    156: '156', 157: 'smoke_157', 158: 'minigame/zero',
    159: 'minigame/copy_x', 160: 'minigame/phantom/icon', 161: 'minigame/harpuia',
    162: 'resistance_base/painting/mmbn', 163: 'resistance_base/graffiti/zero1', 164: 'resistance_base/graffiti/ciel',
    165: 'resistance_base/graffiti/zero2', 166: 'resistance_base/painting/ciel', 167: 'life_energy/default',
    168: 'life_energy/x', 169: 'life_energy/tank', 170: 'ecrystal/default',
    171: 'ecrystal/ball', 172: 'ecrystal/green', 173: 'exlife/default',
    174: 'exlife/blue', 175: 'exlife/green', 176: 'result_disk/default',
    177: 'result_disk/blue', 178: 'result_disk/red', 179: '179',
    180: 'ocean/childre_ship', 181: 'ocean/sea_level_button', 182: 'ocean/182',
    183: 'ocean/childre_ship_sonic_wave', 184: 'x', 185: 'omega_zx_floating_rock',
    186: '186', 187: 'resistance/alouette', 188: 'resistance/kiss',
    189: 'resistance/faucon', 190: 'resistance/hirondelle', 191: 'resistance/autruche',
    192: 'resistance/rocinolle', 193: 'resistance/doigt', 194: 'resistance/cerveau',
    195: 'resistance/hibou', 196: 'resistance/andrew', 197: 'resistance/menart',
    198: 'resistance/perroquiet', 199: 'resistance/pic', 200: 'smoke',
    201: 'resistance/operator', 202: 'resistance_base/202', 203: 'iceblock',
    204: 'resistance_base/204', 205: 'mission_mugshot/first4', 206: 'mission_mugshot/middle4',
    207: 'mission_mugshot/done', 208: 'mission_mugshot/later4', 209: 'number',
    210: 'lever_switch/yellow', 211: 'menu/border', 212: 'enemy/pantheon_fist',
    213: 'enemy/cattatank', 214: 'enemy/spearook', 215: '215',
    216: 'resistance_base/cat/216', 217: 'resistance_base/cat/217', 218: 'resistance_base/seagull',
    219: 'enemy/shellcrawler', 220: 'enemy/cannon_hopper', 221: 'enemy/mettaur',
    222: 'structural_steel', 223: 'light_switch', 224: 'rubble',
    225: 'omega_white/body', 226: 'container/crashed', 227: 'container/crashed',
    228: 'container/crashed', 229: 'subtank', 230: 'resistance_base/flying_fish',
    231: 'resistance_base/plant', 232: 'ciel_minigame/232', 233: 'ciel_minigame/233',
    234: 'ciel_minigame/234', 235: '235', 236: 'spark',
    237: 'rock_237', 238: '238', 239: 'fish/angel_fish',
    240: 'fish/sea_bream', 241: 'fish/crab', 242: 'fish/school',
    243: '243', 244: 'copy_x_minigame_slot', 245: 'boss_human/hellbat',
    246: 'boss_human/childre', 247: 'boss_human/blazin', 248: 'boss_human/deathtanz',
    249: 'boss_human/glacierle', 250: 'boss_human/cubit', 251: 'boss_human/tretista',
    252: 'boss_human/volteel', 253: '253',
}

# 顶层类目（英文）：objects 的一级组名 -> 顶层目录
#   enemy / boss_human / omega_white ... 等敌人与 BOSS 部件 -> enemies
#   menu / mission_mugshot / minigame -> menu
#   其余（机关、道具、抵抗军、门、平台等）仍留在 objects
OBJECT_TOP = {
    'enemy': 'enemies', 'boss_human': 'enemies', 'omega_white': 'enemies',
    'omega_zx_floating_rock': 'enemies', 'copy_x': 'enemies', 'copy_x_minigame_slot': 'enemies',
    'pantheon_aqua_mod': 'enemies', 'locomo_if': 'enemies', 'fefnir_fireball': 'enemies',
    'deathtanz': 'enemies', 'glacierle': 'enemies', 'childre': 'enemies', 'blizzack': 'enemies',
    'anubis': 'enemies', 'phantom': 'enemies', 'wormer': 'enemies', 'mother_elf': 'enemies',
    'bee_server': 'enemies', 'rock_237': 'enemies',
    'menu': 'menu', 'mission_mugshot': 'menu', 'minigame': 'menu',
}

SIZES = {
    0: [(1, 1), (2, 2), (4, 4), (8, 8)],
    1: [(2, 1), (4, 1), (4, 2), (8, 4)],
    2: [(1, 2), (1, 4), (2, 4), (4, 8)],
}


def lz77(data):
    """GBA LZ77（0x10 头）解压。热路径：用 bytearray 切片扩展代替逐字节 append。"""
    if not data or data[0] != 0x10:
        return None
    size = data[1] | (data[2] << 8) | (data[3] << 16)
    out = bytearray()
    p = 4
    ln = len(data)
    while len(out) < size:
        if p >= ln:
            return None
        flags = data[p]
        p += 1
        for bit in (0x80, 0x40, 0x20, 0x10, 0x08, 0x04, 0x02, 0x01):
            if len(out) >= size:
                break
            if flags & bit:
                if p + 1 >= ln:
                    return None
                b1 = data[p]
                b2 = data[p + 1]
                p += 2
                cnt = (b1 >> 4) + 3
                s = len(out) - (((b1 & 0x0F) << 8) | b2) - 1
                if s < 0:
                    return None
                if s + cnt <= len(out):
                    out += out[s:s + cnt]
                else:
                    chunk = out[s:]
                    while len(chunk) < cnt:
                        chunk = chunk + chunk
                    out += chunk[:cnt]
                over = len(out) - size
                if over > 0:
                    del out[size:]
            else:
                if p >= ln:
                    return None
                out.append(data[p])
                p += 1
    return bytes(out[:size])


_GFX_MISS = object()


class Rom:
    def __init__(self, path):
        self.path = path
        self.data = open(path, 'rb').read()
        self.n = len(self.data)
        self._gfx_memo = {}

    def u16(self, o):
        return struct.unpack_from('<H', self.data, o)[0]

    def u32(self, o):
        return struct.unpack_from('<I', self.data, o)[0]

    def game_code(self):
        return self.data[0xAC:0xAC + 4].decode('ascii', 'replace')

    # ---------- 调色板 ----------
    def _pal_ok(self, off):
        if not (0 <= off < self.n - 32):
            return False
        w = [self.u16(off + i * 2) for i in range(16)]
        if w[0] != 0x4A49 or w[5] != 0x7FFF:
            return False
        r2, g2, b2 = w[2] & 31, (w[2] >> 5) & 31, (w[2] >> 10) & 31
        if not (r2 < 8 and g2 < 12 and b2 >= 12):
            return False
        return len(set(w)) >= 10

    def find_palette(self):
        cand = PAL_OFFSETS.get(self.game_code())
        if cand is not None and self._pal_ok(cand):
            return cand
        pat = struct.pack('<H', 0x4A49)
        i = self.data.find(pat)
        while i >= 0:
            if i % 2 == 0 and self._pal_ok(i):
                return i
            i = self.data.find(pat, i + 1)
        return PAL_OFF

    def palette(self, off=None):
        if off is None:
            off = self.find_palette()
        out = []
        for i in range(16):
            v = self.u16(off + i * 2)
            out.append(((v & 31) * 255 // 31, ((v >> 5) & 31) * 255 // 31,
                        ((v >> 10) & 31) * 255 // 31, 0 if i == 0 else 255))
        return out

    def palette_at(self, off):
        return self.palette(off)

    # ---------- 图形 ----------
    def _gfx_entry(self, t):
        # 同一 graphics 地址会被反复解析（每帧渲染都取一次图块集）→ 记忆化（返回浅拷贝，调用方随意改键不影响缓存）
        memo = self._gfx_memo
        hit = memo.get(t, _GFX_MISS)
        if hit is not _GFX_MISS:
            return dict(hit) if hit is not None else None
        v = self._parse_gfx_entry(t)
        memo[t] = v
        return dict(v) if v is not None else None

    def _parse_gfx_entry(self, t):
        if t < 0 or t + 12 > self.n:
            return None
        src = t + self.u32(t)
        d4 = self.u32(t + 4)
        size = d4 & 0x3FFFFF
        props = self.u16(t + 10)
        bpp8 = bool(props & 0x40)
        bpp4 = bool(props & 0x20)
        if not (bpp8 or bpp4):
            return None
        tile = 64 if bpp8 else 32
        if size == 0 or size > 0x80000:
            return None
        if not (0 <= src < self.n):
            return None
        chunk = self.data[src:src + size * 2 + 0x2000]
        if props & 2:
            # size 是压缩后的长度，解压后的长度以 LZ77 头为准（不能拿 size 去截断）
            data = lz77(chunk)
            if data is None:
                return None
            data = data[:len(data) - (len(data) % tile)]
        else:
            data = chunk[:size]
            if len(data) < size:
                return None
            data = data[:len(data) - (len(data) % tile)]
        return {'tiles': data, 'bpp': 8 if bpp8 else 4, 'pal': None,
                'row': self.u16(t + 8), 'tile': d4 >> 22}

    def palette_n(self, off, size):
        n = max(2, min(256, size // 2))
        out = []
        for i in range(n):
            v = self.u16(off + i * 2)
            out.append(((v & 31) * 255 // 31, ((v >> 5) & 31) * 255 // 31,
                        ((v >> 10) & 31) * 255 // 31, 0 if i == 0 else 255))
        return out

    def _pal_after(self, t):
        """尝试把 t+12 处当作 Palette 结构"""
        pa = t + 12 + self.u32(t + 12)
        psz = self.u16(t + 16)
        if not (0 <= pa < self.n - 1024 and 16 <= psz <= 1024 and psz % 2 == 0):
            return None
        words = [self.u16(pa + i * 2) for i in range(min(16, psz // 2))]
        if any(w > 0x7FFF for w in words):     # 含指针/垃圾数据
            return None
        if len(set(words)) < 3:
            return None
        return self.palette_n(pa, psz)

    def graphics(self, idx, prefer_inline=True):
        e = GFX_TBL + idx * 4
        t0 = e + self.u32(e)

        def parse(stride):
            out = []
            t = t0
            while len(out) < 64:
                g = self._gfx_entry(t)
                if g is None:
                    break
                g['pal'] = self._pal_after(t)
                g['addr'] = t
                out.append(g)
                t += stride
            return out

        a12 = parse(12)
        a20 = parse(20)
        c12, c20 = len(a12), len(a20)
        p12 = sum(1 for g in a12 if g['pal'])
        p20 = sum(1 for g in a20 if g['pal'])
        if c20 > c12:
            use = a20
        elif c12 > c20:
            use = a12
        elif p20 > p12:
            use = a20
        else:
            use = a12
        if not prefer_inline:
            for g in use:
                g['pal'] = None
        # 同组调色板继承
        first = None
        for g in use:
            if g['pal']:
                first = g['pal']
                break
        if first:
            for g in use:
                if not g['pal']:
                    g['pal'] = first
        return use

    # ---------- metasprite ----------
    def metasprites(self, idx, table=META_TBL):
        v = self.u32(table + idx * 4)
        if not (0x08000000 <= v < 0x08000000 + self.n):
            return []
        p = v - 0x08000000
        cnt = self.u16(p) // 4
        if cnt <= 0 or cnt > 400:
            return []
        out = []
        for i in range(cnt):
            e = p + i * 4
            ofs = self.u16(e)
            c = self.data[e + 2]
            sheet = self.data[e + 3]
            subs = []
            for j in range(c):
                s = p + ofs + j * 4
                if s + 4 > self.n:
                    break
                attr = self.u16(s)
                x = self.data[s + 2]
                y = self.data[s + 3]
                if x > 127:
                    x -= 256
                if y > 127:
                    y -= 256
                subs.append((attr, x, y))
            out.append({'sheet': sheet, 'subs': subs})
        return out

    # ---------- 动画 ----------
    def animations(self, idx, table=ANIM_TBL):
        v = self.u32(table + idx * 4)
        if not (0x08000000 <= v < 0x08000000 + self.n):
            return []
        p = v - 0x08000000
        first = self.u32(p)
        if not (0x08000000 <= first < 0x08000000 + self.n):
            return []
        cnt = (first - (0x08000000 + p)) // 4
        if cnt <= 0 or cnt > 256:
            return []
        out = []
        for i in range(cnt):
            sv = self.u32(p + i * 4)
            if not (0x08000000 <= sv < 0x08000000 + self.n):
                out.append([])
                continue
            sp = sv - 0x08000000
            frames = []
            for _ in range(400):
                if not (0 <= sp < self.n - 1):
                    break
                fi = self.data[sp]
                dur = self.data[sp + 1]
                sp += 2
                if dur in (0xFE, 0xFF):
                    break
                frames.append((fi, dur))
            out.append(frames)
        return out

    def header_info(self):
        """GBA 头：0xA0~0xAB 标题、0xAC~0xAF 游戏编号、0xBD 头校验(CRC)"""
        title = self.data[0xA0:0xAC].decode('ascii', 'replace').replace('\x00', ' ').strip()
        code = self.data[0xAC:0xB0].decode('ascii', 'replace').strip()
        crc = self.data[0xBD]
        return title, code, crc

    def check(self):
        title, code, crc = self.header_info()
        tag = 'code %s | CRC 0x%02X' % (code or '?', crc)
        if code != 'BZ3J':
            return False, 'Unsupported ROM (%s). Need the JP version (BZ3J).' % tag
        try:
            if not (0x08000000 <= self.u32(ANIM_TBL) < 0x08000000 + self.n):
                return False, 'animation table check failed (%s)' % tag
            if not (0x08000000 <= self.u32(META_TBL) < 0x08000000 + self.n):
                return False, 'metasprite table check failed (%s)' % tag
            e = GFX_TBL
            if not (0 <= e + self.u32(e) < self.n - 12):
                return False, 'graphic table check failed (%s)' % tag
        except Exception:
            return False, 'table check error (%s)' % tag
        return True, 'ROM OK | %s' % tag


def render_frame(meta, gfx, default_pal, force_pal=None):
    subs = meta['subs']
    if not subs or meta['sheet'] >= len(gfx):
        return None
    g = gfx[meta['sheet']]
    sheet = g['tiles']
    bpp8 = g['bpp'] == 8
    stride = 64 if bpp8 else 32
    pal = force_pal or g['pal'] or default_pal
    sizes = [SIZES[(s[0] >> 14) & 3][(s[0] >> 12) & 3] for s in subs]
    minx = min(s[1] for s in subs)
    miny = min(s[2] for s in subs)
    maxx = max(s[1] + w[0] * 8 for s, w in zip(subs, sizes))
    maxy = max(s[2] + w[1] * 8 for s, w in zip(subs, sizes))
    W, H = maxx - minx, maxy - miny
    if W <= 0 or H <= 0 or W > 336 or H > 336:
        return None
    img = Image.new('RGBA', (W, H), (0, 0, 0, 0))
    px = img.load()
    # GBA OAM: 下标越小越靠前；引擎按 metasprite 列表顺序写入 OAM，
    # 所以列表第一个子精灵在最上层 —— 按逆序绘制，最后画的才会被盖住。
    for (attr, sx, sy), (tw, th) in reversed(list(zip(subs, sizes))):
        t0 = attr & 0x3FF
        hf = (attr >> 10) & 1
        vf = (attr >> 11) & 1
        for ty in range(th):
            for tx in range(tw):
                # OAM 翻转是翻整个子精灵：图块排列也要一起翻（不只是 8x8 内部像素）
                stx = (tw - 1 - tx) if hf else tx
                sty = (th - 1 - ty) if vf else ty
                o = (t0 + sty * tw + stx) * stride
                if o + stride > len(sheet):
                    continue
                for yy in range(8):
                    for xx in range(8):
                        if bpp8:
                            v = sheet[o + yy * 8 + xx]
                        else:
                            byte = sheet[o + yy * 4 + xx // 2]
                            v = (byte & 0x0F) if xx % 2 == 0 else (byte >> 4)
                        if v == 0 or v >= len(pal):
                            continue
                        dx = sx - minx + tx * 8 + (7 - xx if hf else xx)
                        dy = sy - miny + ty * 8 + (7 - yy if vf else yy)
                        if 0 <= dx < W and 0 <= dy < H:
                            px[dx, dy] = pal[v]
    return img


def gray_ramp():
    return [(i, i, i, 0 if i == 0 else 255) for i in range(256)]


def tiles_preview(tiles, bpp, pal, row=0, banks=None):
    """banks: {tile号: 该 tile 在 tilemap 里用的 bank（相对调色板起点）}。
    多 bank 的背景图块表用得上，否则非第一个 bank 的图块会串色。"""
    stride = 64 if bpp == 8 else 32
    nt = len(tiles) // stride
    if nt == 0:
        return None
    per = 16
    if row:
        tpr = row // 8          # rowsize 是每行像素数
        if 1 <= tpr <= 64:
            per = tpr
    rows = (nt + per - 1) // per
    if rows > 1024:
        return None
    if bpp == 8 and (not pal or len(pal) < 256):
        pal = gray_ramp()
    img = Image.new('RGBA', (per * 8, rows * 8), (0, 0, 0, 0))
    px = img.load()
    for t in range(nt):
        ox, oy = (t % per) * 8, (t // per) * 8
        o = t * stride
        for yy in range(8):
            for xx in range(8):
                if bpp == 8:
                    v = tiles[o + yy * 8 + xx]
                else:
                    byte = tiles[o + yy * 4 + xx // 2]
                    v = (byte & 0x0F) if xx % 2 == 0 else (byte >> 4)
                if v and v < len(pal):
                    bi = 0
                    if banks is not None and bpp == 4:
                        b = banks.get(t)
                        if b is None:
                            b = 0
                        bi = b * 16
                    if 0 <= bi + v < len(pal):
                        px[ox + xx, oy + yy] = pal[bi + v]
    return img


PANIM_OFFSETS = 0x5B5CD0     # gPlttAnimDataOffsets
PANIM_SCRIPTS = 0x5BE764     # gPlttAnimScriptTable


def panim_load(rom, pid):
    """读一条调色板动画（palanim.ts 的格式）。
    返回 {'start': 起始色索引, 'n': 色数, 'colors': [帧][色], 'script': [(帧号, 时长)]}。"""
    if pid < 0 or pid >= 280:
        return None
    e = PANIM_OFFSETS + pid * 4
    if e + 4 > rom.n:
        return None
    a = e + rom.u32(e)
    if not (0 <= a < rom.n - 4):
        return None
    frames = rom.data[a]
    start = rom.data[a + 1]
    end = rom.data[a + 2]
    n = end - start + 1
    if not (0 < frames <= 64 and 0 < n <= 16):
        return None
    if a + 4 + frames * n * 2 > rom.n:
        return None
    cols = []
    for f in range(frames):
        o = a + 4 + n * 2 * f
        cols.append([rom.u16(o + j * 2) for j in range(n)])
    seq = []
    se = PANIM_SCRIPTS + pid * 4
    if se + 4 <= rom.n:
        sp = rom.u32(se)
        if 0x08000000 <= sp < 0x08000000 + rom.n:
            s = sp - 0x08000000 + 4
            for j in range(64):
                if s + j * 2 + 1 >= rom.n:
                    break
                p = rom.data[s + j * 2]
                op = rom.data[s + j * 2 + 1]
                if op in (0xFE, 0xFF):
                    break
                if p < frames:
                    seq.append((p, op))
    return {'start': start & 0xF, 'start_raw': start, 'end_raw': end, 'n': n, 'colors': cols, 'script': seq}


# 反编译里用 StartPaletteAnimation 挂在对应对象上的调色板动画（可多个 = 不同变体）
# 084 LocomoIfBody: PANIM_245=炎 / PANIM_247=氷（locomo_if.c）
# Omega White（omega1w.c）/ Omega Gold（omega1g.c）共用同一批 OMEGA 图形，差异就在调色板动画：
#   PANIM_271 @640 → OBJ bank 4：手 OM009 / 身 OM225 的「金色」配色（只有 Omega Gold 战会覆盖；
#              普通存档色板是绿手/红身 = Omega White，两套都导出）
#   PANIM_11  @672 → OBJ bank 5：光环 OM010 的 12 帧白绿闪动（White & Gold 都开）
#   PANIM_102/103 @768 → OBJ bank 8：剑 OM101 的 6+6 帧紫闪（Omega Gold）
OBJECT_PANIM = {84: [245, 247], 171: [171], 172: [172],
                176: [176], 177: [177], 178: [178],
                9: [271], 225: [271], 10: [11], 101: [102, 103]}
# 在 Init 里就 StartPaletteAnimation 的对象（初始调色板在游戏里从不显示，按动画分别挂 PANIM）：
# 097 CopyX97（copy_x_glow.c）：整个策划只在 Copy X 战出场/反射激光时出现，精灵只占 4 个 32x32 象限
#   anim0 水平 / anim1 斜向 反射激光蓄力: PANIM_97  @0x300 (OBJ bank 8)，f00..f15 每帧 3 tick = 48 tick（= 动画时长 48）
#   anim2 装甲变身: PANIM_101 @0x280 (Copy X 本体 bank 4) + PANIM_96 @0x300 (光球 bank 8)，
#         脚本从 f01 起，45 tick 的精灵动画正好走完 f01..f15（就是游戏里 15 帧的光球）
OBJECT_PANIM_TIMELINE = {97: {0: 97, 1: 97, 2: 96}}
# 按动画切 palID 的对象（armor_icons.c / weapon_icon.c / hp.c / cursor_square.c）：014 芯片图标
#   默认 bank 4（= dst）：武器/HP/光标/元素身体芯片 7,8,9
#   bank 5：护甲芯片 = armor_icons.c 里的 sHeadChipMotions(27,30,28,29)、
#           sBodyChipMotions 前三个(31,36,35)、sFootChipMotions(37~44)
#   32/33/34 是 7/8/9 的复制版（多一条左侧色条），跟 7/8/9 一样用 bank 4
OBJECT_ANIM_BANK = {14: (0, {a: 1 for a in [27, 28, 29, 30, 31, 35, 36] + list(range(37, 45))})}


def _u16_rgba(v):
    return ((v & 31) * 255 // 31, ((v >> 5) & 31) * 255 // 31,
            ((v >> 10) & 31) * 255 // 31, 255)


def panim_states(rom, pids, base_pal, include_base=True):
    """把若干调色板动画的帧叠到 base_pal 上，返回去重后的状态列表（含初始）。
    去重只比 RGB（不考虑 alpha：base_pal 的 0 号色是透明、PANIM 给的是不透明，同一颜色不算新状态）。"""
    if not pids or not base_pal:
        return None
    states = [list(base_pal)] if include_base else []
    seen = {tuple(c[:3] for c in base_pal)} if include_base else set()
    for pid in pids:
        pi = panim_load(rom, pid)
        if not pi:
            continue
        order = [f for f, _ in pi['script']] or list(range(len(pi['colors'])))
        for fr in order:
            p = list(base_pal)
            for k, c in enumerate(pi['colors'][fr]):
                i = pi['start'] + k
                if 0 <= i < len(p):
                    p[i] = _u16_rgba(c)
            sig = tuple(c[:3] for c in p)
            if sig in seen:
                continue
            seen.add(sig)
            states.append(p)
    if len(states) == 1:
        return None
    return states


def object_panim_states(rom, idx, base_pal):
    """返回该对象可能的调色板状态列表（含初始状态）。没动画就返回 None。"""
    return panim_states(rom, OBJECT_PANIM.get(idx), base_pal)


def _anim_ticks(frames):
    """一条精灵动画的 tick 数（首帧时长 = frame + 1，其余 = frame，同 Anim_Play/Anim_Update）。"""
    n = 0
    for i, (_mi, dur) in enumerate(frames):
        n += dur + 1 if i == 0 else dur
    return n


def object_anim_panim_palettes(rom, pid, base_pal, frames):
    """一条动画播放期间实际出现的调色板状态（按游戏播放顺序，去重）。"""
    if pid is None or not base_pal or not frames:
        return []
    pi = panim_load(rom, pid)
    if not pi or not pi['colors']:
        return []
    seq = pi['script'] or [(f, 1) for f in range(len(pi['colors']))]
    tl = _panim_states_timeline(seq, _anim_ticks(frames))
    out = []
    seen = set()
    for state in tl:
        if state in seen:
            continue
        seen.add(state)
        p = list(base_pal)
        for k, c in enumerate(pi['colors'][state]):
            i = pi['start'] + k
            if 0 <= i < len(p):
                p[i] = _u16_rgba(c)
        out.append(p)
    return out


def bg_panim_states(rom, entries, base_pal, dst):
    """BG 调色板动画。entries = [(PANIM id, StartPaletteAnimation 的第 2 个参数), ...]
    PANIM 数据的 start 字节按 TransferPalettes 的规则换算成 gPaletteManager.buf 里的绝对色号，
    再减掉这块调色板的起始 bank（dst * 16）得到 base_pal 的下标。"""
    if not entries or not base_pal:
        return None
    groups = []
    for pid, arg in entries:
        pi = panim_load(rom, pid)
        if not pi:
            continue
        raw = pi['start_raw']
        if (arg & 0x1FF) == 0:
            abs_c = (arg >> 1) + raw
        else:
            abs_c = (arg >> 1) + (raw & 0xF)
        rel = abs_c - dst * 16
        n = pi['n']
        if rel < 0 or rel + n > len(base_pal):
            continue
        order = [f for f, _ in pi['script']] or list(range(len(pi['colors'])))
        uniq = []
        seen = set()
        for fr in order:
            cols = tuple(_u16_rgba(c) for c in pi['colors'][fr])
            if cols in seen:
                continue
            seen.add(cols)
            uniq.append(cols)
        if uniq:
            groups.append((rel, uniq))
    if not groups:
        return None
    cur = [list(base_pal)]
    for rel, uniq in groups:
        nxt = []
        seen = set()
        for st in cur:
            for cols in uniq:
                p = list(st)
                for k, c in enumerate(cols):
                    p[rel + k] = c
                sig = tuple(p)
                if sig in seen:
                    continue
                seen.add(sig)
                nxt.append(p)
        cur = nxt
    out = [list(base_pal)]
    seen = {tuple(base_pal)}
    for p in cur:
        sig = tuple(p)
        if sig in seen:
            continue
        seen.add(sig)
        out.append(p)
    return out if len(out) > 1 else None


def palette_of_entry(rom, table_addr, idx, stride=20, limit=400):
    """取 ColorGraphic 项的调色板。若该项是 NO_PAL（size=0），在同一张表里找
    写入同一个 bank(dst) 的调色板来替代（如 235 TiunTiun 用 bank 14 = CommonEffect 的）。"""
    p = table_addr + idx * stride
    if p + 20 > rom.n:
        return None
    psz = rom.u16(p + 16)
    if 16 <= psz <= 1024 and psz % 2 == 0:
        pa = p + 12 + rom.u32(p + 12)
        if 0 <= pa < rom.n - 32:
            return rom.palette_n(pa, psz)
    dst = rom.data[p + 19]
    for k in range(limit):
        q = table_addr + k * stride
        if q == p or q + 20 > rom.n:
            continue
        psz2 = rom.u16(q + 16)
        if not (16 <= psz2 <= 1024 and psz2 % 2 == 0) or rom.data[q + 19] != dst:
            continue
        pa2 = q + 12 + rom.u32(q + 12)
        if 0 <= pa2 < rom.n - 32:
            return rom.palette_n(pa2, psz2)
    return None


def export_color_table(rom, table_addr, out_dir, default_pal, labels=None, log=print, limit=400, prefix=''):
    """导出一张 ColorGraphic 表（20 字节/项）为图块集 PNG"""
    labels = labels or {}
    os.makedirs(out_dir, exist_ok=True)
    made = 0
    for k in range(limit):
        p = table_addr + k * 20
        if p + 20 > rom.n:
            break
        size = rom.u32(p + 4) & 0x3FFFFF
        if size == 0:
            continue
        g = rom._gfx_entry(p)
        if g is None:
            continue
        pal = palette_of_entry(rom, table_addr, k)
        if pal:
            if g['bpp'] == 8:
                # 8bpp 的调色板是「一整块」放在 dst 指定的 bank 里，
                # 索引是 0..255 绝对号，必须展开成 256 色再说
                full = [(0, 0, 0, 0)] * 256
                base = rom.data[p + 19] * 16
                for i, c in enumerate(pal):
                    if base + i < 256:
                        full[base + i] = c
                pal = full
            g['pal'] = pal
        if table_addr == DIALOG_TABLE and g['bpp'] == 4 and len(g['tiles']) == 20 * 32:
            continue    # 对话框 9-slice 零件，改用 msgbox 拼好的窗口（导出到同一个 dialog 目录）
        banks = None
        if table_addr == BG_TABLE and g['bpp'] == 4:
            e = BG_MAP_TABLE + k * 4
            t = e + rom.u32(e)
            if 0 <= t < rom.n - 8 and rom.u32(t) == 0x00010001:
                w, h = rom.u16(t + 4), rom.u16(t + 6)
                if 1 <= w <= 64 and 1 <= h <= 64:
                    dst = rom.data[p + 19]
                    tbase = g.get('tile', 0)
                    banks = {}
                    for i in range(w * h):
                        en = rom.u16(t + 8 + i * 2)
                        tid = (en & 0x3FF) - tbase
                        if tid not in banks:
                            banks[tid] = ((en >> 12) & 0xF) - dst
        if banks is None and table_addr == OBJECT_TABLE and g['bpp'] == 4 and g['pal']:
            nb = len(g['pal']) // 16
            nt = len(g['tiles']) // 32
            if nb > 1 and nt == nb * 64:
                # 205/206/208 任务头像：每 64 格（一张 64x64）用一个 bank
                banks = {t: t // 64 for t in range(nt)}
        img = tiles_preview(g['tiles'], g['bpp'], g['pal'] or default_pal, g.get('row', 0), banks)
        if img is None:
            continue
        name = labels.get('%03d' % k, 'entry')
        img.save(os.path.join(out_dir, '%s%03d_%s%s.png' % (
            prefix, k, safe_name(name), '_8bpp' if g['bpp'] == 8 else '')))
        made += 1
    log('  %s: %d' % (os.path.basename(out_dir), made))
    return made


MSG_FULL_W8 = 28


def compose_msgbox(rom, idx, default_pal, w8=MSG_FULL_W8, table=None, mugshot=None,
                   mugshot_right=False, inline=False):
    """按 src/bg0/msg_window.c 拼对话框（完全打开的状态，30 列 = 240px）：
      - 默认：8 行 x (w8+2) 列普通窗口（MsgWin_DrawMugshotWindow 的 NO_MUGSHOT 分支）
      - mugshot=DIALOG_TABLE 索引：头像框版，内嵌 6x6 头像图块；mugshot_right 镜像到右侧；
        mugshot=-1 只画框不嵌头像
      - inline=True：底部的 4 行 inline 窗口（MsgWin_DrawInlineWindow）
    窗口图块（MsgBox 20 格）用本图调色板（bank 0），头像图块用头像自己的调色板（bank 1）。"""
    table = table or DIALOG_TABLE
    p = table + idx * 20
    g = rom._gfx_entry(p)
    if g is None or g['bpp'] != 4:
        return None
    tiles = g['tiles']
    pal = palette_of_entry(rom, table, idx) or default_pal
    W = (w8 + 2) * 8
    rows = 4 if inline else 8
    img = Image.new('RGBA', (W, rows * 8), (0, 0, 0, 0))
    px = img.load()

    def clear(cx, cy):
        for yy in range(8):
            for xx in range(8):
                px[cx * 8 + xx, cy * 8 + yy] = (0, 0, 0, 0)

    def put(t, cx, cy, xflip=False):
        # 地图项是整格替换（不是叠画），先清空该格再写，否则上一张图块的残留像素会留下
        clear(cx, cy)
        _blit_tile8(px, cx * 8, cy * 8, tiles, t, pal, hf=xflip)

    last = W // 8 - 1
    if inline:
        for cx in range(W // 8):
            if cx == 0:
                for r, t in enumerate((1, 2, 3, 4)):
                    put(t, cx, r)
            elif cx == last:
                for r, t in enumerate((1, 2, 3, 4)):
                    put(t, cx, r, xflip=True)
            else:
                put(5, cx, 0)
                put(6, cx, 3)
        return img

    for cx in range(W // 8):
        put(5, cx, 0)
        put(6, cx, 7)
    for r, t in enumerate((1, 2, 7, 7, 7, 7, 3, 4)):
        put(t, 0, r)
        put(t, last, r, xflip=True)
    if mugshot is None:
        return img

    if mugshot == -1:
        mt = b''
        mpal = default_pal
    else:
        gm = rom._gfx_entry(table + mugshot * 20)
        mpal = palette_of_entry(rom, table, mugshot) or default_pal
        mt = gm['tiles'] if gm is not None else b''

    def putm(ti, cx, cy, xflip=False):
        clear(cx, cy)
        if ti < 0 or (ti + 1) * 32 > len(mt):
            return
        _blit_tile8(px, cx * 8, cy * 8, mt, ti, mpal, hf=xflip)

    if not mugshot_right:
        # 头像框在左（列 0..7）：外框 8,9,12x4,10,11；内框 13,14,17x4,15,16；上/下 18/19
        for r, t in enumerate((8, 9, 12, 12, 12, 12, 10, 11)):
            put(t, 0, r)
        for r, t in enumerate((13, 14, 17, 17, 17, 17, 15, 16)):
            put(t, 7, r)
        for cx in range(1, 7):
            put(18, cx, 0)
            put(19, cx, 7)
        for r in range(6):
            for c in range(6):
                putm(r * 6 + c, 1 + c, 1 + r)
    else:
        # 头像框在右（列 x0..last）：xflip 镜像，头像图块也 xflip + 列反序
        x0 = last - 7
        for r, t in enumerate((13, 14, 17, 17, 17, 17, 15, 16)):
            put(t, x0, r, xflip=True)
        for r, t in enumerate((8, 9, 12, 12, 12, 12, 10, 11)):
            put(t, last, r, xflip=True)
        for cx in range(x0 + 1, x0 + 7):
            put(18, cx, 0, xflip=True)
            put(19, cx, 7, xflip=True)
        for r in range(6):
            for c in range(6):
                putm(r * 6 + (5 - c), x0 + 1 + c, 1 + r, xflip=True)
    return img


def export_msgboxes(rom, out_dir, default_pal, labels=None, log=print):
    """对话框：20 图块的 MsgBox（000 / 058~065）拼成 240x64 窗口，再导出左/右头像框版、
    底部 inline 窗口；36 图块的头像（002~057）各自拼进窗口（左/右）。
    另导出 JIS 字体的 ▼ 箭头（gAsciiCaret = "^"，sFontJIS 第 62 格）。"""
    labels = labels or {}
    os.makedirs(out_dir, exist_ok=True)
    boxes = []
    mugs = []
    for k in range(400):
        p = DIALOG_TABLE + k * 20
        if p + 20 > rom.n:
            break
        g = rom._gfx_entry(p)
        if g is None or g['bpp'] != 4:
            continue
        n = len(g['tiles']) // 32
        if n == 20:
            boxes.append(k)
        elif n == 36:
            mugs.append(k)
    made = 0
    for k in boxes:
        name = safe_name(labels.get('%03d' % k, 'MsgBox%d' % k))
        for suffix, kw in (('', {}),
                           ('_mugshot_left', {'mugshot': -1}),
                           ('_mugshot_right', {'mugshot': -1, 'mugshot_right': True}),
                           ('_inline', {'inline': True})):
            img = compose_msgbox(rom, k, default_pal, **kw)
            if img is None:
                continue
            img.save(os.path.join(out_dir, 'dialog_%03d_%s%s.png' % (k, name, suffix)))
            made += 1
    for k in mugs:
        name = safe_name(labels.get('%03d' % k, 'Mugshot%d' % k))
        for suffix, right in (('_window', False), ('_window_right', True)):
            img = compose_msgbox(rom, 0, default_pal, mugshot=k, mugshot_right=right)
            if img is None:
                continue
            img.save(os.path.join(out_dir, 'dialog_%03d_%s%s.png' % (k, name, suffix)))
            made += 1
    # ▼ 箭头：TextPrinter_PrintJIS(gAsciiCaret, ...) 用 JIS 字体 tile 960+0x5E-0x20 = 1022，字模是 sFontJIS[62]
    fpal = _font_pal(rom, FONT_PAL)
    img = Image.new('RGBA', (8, 8), (0, 0, 0, 0))
    px = img.load()
    o = FONT_JIS + 62 * 32
    for yy in range(8):
        for xx in range(8):
            b = rom.data[o + yy * 4 + xx // 2]
            v = (b & 0xF) if xx % 2 == 0 else (b >> 4)
            if v and v < len(fpal):
                px[xx, yy] = fpal[v]
    img.save(os.path.join(out_dir, 'dialog_caret_down.png'))
    made += 1
    log('  msgbox: %d' % made)
    return made


# 精灵（Cyber Elf）菜单头像表 gElfMugshotGraphics（src/data/graphic_table/cyberelf.s）：
# 0x08635F24 起 48 项（0..42 精灵头像，43..47 分类图标），每项 16 图块 = 32x32（row=32px），
# 调色板 dst=11（43..45 是 16 色），不在 BG/DIALOG/OBJECT/CHARA 任何一张表里，之前漏导了。
ELF_MUGSHOT_TABLE = 0x635F24
ELF_MUGSHOT_NAMES = {
    0: 'MartinaA', 1: 'MartinaB', 2: 'MartinaC', 3: 'NurseRedA', 4: 'NurseRedB',
    5: 'NurseBlueA', 6: 'NurseBlueB', 7: 'NurseBlueC', 8: 'NurseBlueB_2', 10: 'NurseGreen',
    12: 'Cloppe', 13: 'SlimeA', 14: 'SlimeB', 15: 'SlimeC', 16: 'CheetahA', 17: 'CheetahB',
    18: 'MayaA', 19: 'MayaB', 20: 'KwappaA', 21: 'KwappaB', 22: 'GambulA', 23: 'GambulB',
    24: 'Bird', 25: 'SeaOtter', 26: 'Bee', 27: 'Archix', 28: 'ByseA', 29: 'ByseB',
    30: 'ByseC', 31: 'Dylphina', 32: 'NinjaA', 33: 'NinjaB', 34: 'Miko', 35: 'Clokkle',
    36: 'Metall', 37: 'ArmorA', 38: 'ArmorB', 39: 'Stopx', 40: 'GiantA', 41: 'GiantB',
    42: 'Whistle', 43: 'TypeNurse', 44: 'TypeAnimal', 45: 'TypeHacker',
    46: 'MottdottA', 47: 'MottdottB',
}


def export_cyberelf_mugshots(rom, out_dir, default_pal, log=print):
    """精灵菜单的头像/分类图标（32x32）"""
    os.makedirs(out_dir, exist_ok=True)
    made = 0
    for k in range(48):
        p = ELF_MUGSHOT_TABLE + k * 20
        g = rom._gfx_entry(p)
        if g is None or not g['tiles']:
            continue
        pal = palette_of_entry(rom, ELF_MUGSHOT_TABLE, k) or default_pal
        img = tiles_preview(g['tiles'], g['bpp'], pal, g.get('row', 0))
        if img is None:
            continue
        img.save(os.path.join(out_dir, '%02d_%s.png' % (k, ELF_MUGSHOT_NAMES.get(k, 'Elf%d' % k))))
        made += 1
    log('  cyberelf: %d' % made)
    return made


def compose_bg_map(rom, map_index, bg_gfx_table, gfx_index=None, pal_override=None, extra_gfx=None):
    """gfx_index: 用另一项图形渲染同一张 tilemap（Zero3D 的 9 帧就是这种）
    pal_override: 用指定的 16 色×N 调色板（调色板动画状态）"""
    # MISSION START / FAILED / COMPLETED：图块映射不在 gBgMapOffsets，
    # 而是 telop.c 的 sMissionTilemaps[3][128]（ROM 0x36DCC0），32x4，画在 y=8 开始的位置
    mission = map_index in (11, 12, 13)
    if mission:
        d = 0x36DCC0 + (map_index - 11) * 256
        w, h = 32, 4
        t = None
    else:
        e = BG_MAP_TABLE + map_index * 4
        t = e + rom.u32(e)
        # dummy 表（tilemap.s 里没数据的项）指向同一个地址，直接跳过
        # 注：dummy 标签紧跟在 Tilemap_Capcom 之前，所以 0 号与 dummy 同址，0 号要保留
        if map_index != 0:
            dum = BG_MAP_TABLE + 9 * 4
            if t == dum + rom.u32(dum):
                return None
        if t < 0 or t + 8 > rom.n or rom.u32(t) != 0x00010001:
            return None
        w = rom.u16(t + 4)
        h = rom.u16(t + 6)
        if not (1 <= w <= 64 and 1 <= h <= 64):
            return None
        d = t + 8
    p = bg_gfx_table + (map_index if gfx_index is None else gfx_index) * 20
    g = rom._gfx_entry(p)
    if g is None:
        return None
    pa = p + 12 + rom.u32(p + 12)
    psz = rom.u16(p + 16)
    if not (0 <= pa < rom.n - 1024 and 16 <= psz <= 1024 and psz % 2 == 0):
        return None
    dst = rom.data[p + 19]          # 调色板写入的 bank（bg.h: palette(... dst)）
    ncolors = max(16, min(256, psz // 2))
    # GBA 调色板：共 256 色 = 16 bank；这块调色板从 bank dst 开始放置
    full = [(0, 0, 0, 0)] * 256
    src = pal_override if pal_override else rom.palette_n(pa, psz)
    base = dst * 16
    for i, c in enumerate(src):
        if base + i < 256:
            full[base + i] = (c[0], c[1], c[2], 255)
    tiles = g['tiles']
    if extra_gfx:
        tiles = bytearray(tiles)
        for ex in extra_gfx:
            ge = rom._gfx_entry(bg_gfx_table + ex * 20)
            if ge is not None:
                tiles += ge['tiles']
        tiles = bytes(tiles)
    bpp = g['bpp']
    tbase = g.get('tile', 0)        # 图形载入到显存的 tile 基址，表项是绝对 tile 号
    stride = 64 if bpp == 8 else 32
    img = Image.new('RGBA', (w * 8, h * 8), (0, 0, 0, 0))
    px = img.load()
    banks = {}

    # 若整张图的 tile 号都不在本图形内（图层用阶段图块集），无法静态合成，跳过
    ntiles = len(tiles) // stride
    inside = 0
    for i in range(w * h):
        tt = rom.u16(d + i * 2) & 0x3FF
        if 0 <= tt - tbase < ntiles:
            inside += 1
    if inside == 0:
        return None

    def bank_pal(bank):
        """返回该 bank 在 256 色调色板里的起始索引入口"""
        return 0 if bpp == 8 else bank * 16

    for ty in range(h):
        for tx in range(w):
            ent = rom.u16(d + (ty * w + tx) * 2)
            tile = ent & 0x3FF
            hf = (ent >> 10) & 1
            vf = (ent >> 11) & 1
            db = bank_pal((ent >> 12) & 0xF)
            lt = tile - tbase
            if lt < 0:
                continue
            o = lt * stride
            if o + stride > len(tiles):
                continue
            for yy in range(8):
                for xx in range(8):
                    if bpp == 8:
                        v = tiles[o + yy * 8 + xx]
                    else:
                        byte = tiles[o + yy * 4 + xx // 2]
                        v = (byte & 0x0F) if xx % 2 == 0 else (byte >> 4)
                    if v == 0:
                        continue
                    ci = db + v
                    if ci >= 256:
                        continue
                    c = full[ci]
                    if not c[3]:
                        continue
                    px[tx * 8 + (7 - xx if hf else xx), ty * 8 + (7 - yy if vf else yy)] = (c[0], c[1], c[2], 255)
    # 菜单/过场类整屏 BG 的 tilemap 固定 32 格宽（GBA BG 按 32 格对齐），实际屏幕只有
    # 30 格 = 240px，右边 2 格永远看不到：001 是左边 2 格的复制，113 是填充色。
    # 舞台背景层是滚动/循环贴图，保留 256 宽。
    if w == 32 and map_index not in STAGE_BG_STAGE and map_index not in BG_SCROLL_MAPS:
        img = img.crop((0, 0, 240, img.height))
    bbox = img.getchannel('A').getbbox()
    if bbox is None:
        return None
    if bbox != (0, 0, img.width, img.height):
        img = img.crop(bbox)
    return img


def export_zero3d(rom, out_dir, log=print):
    """菜单里的 Zero 3D 旋转：gZero3DFrames 是 9 张预渲染帧（BG 24..32），
    共用同一张 6x8 模型窗口 tilemap（24 正、25 左右镜像）。"""
    os.makedirs(out_dir, exist_ok=True)
    made = 0
    for i in range(9):
        img = compose_bg_map(rom, 24, BG_TABLE, gfx_index=24 + i)
        if img is not None:
            img.save(os.path.join(out_dir, 'model_%d.png' % i))
            made += 1
        img = compose_bg_map(rom, 25, BG_TABLE, gfx_index=24 + i)
        if img is not None:
            img.save(os.path.join(out_dir, 'model_%d_mirror.png' % i))
            made += 1
    log('  zero3d: %d' % made)
    return made


# bg_map 的调色板动画（telop.c: StartPaletteAnimation(sTelopPalAnims[..], 32)）
BG_PANIM = {
    2: [(240, 416)],          # TitleScreen: intro.c StartPaletteAnimation(PANIM_240, 416)
    6: [(64, 0)],             # Minigame select: intro.c Intro_SelectMinigame StartPaletteAnimation(PANIM_64, 0)
    11: [(205, 32)],          # Mission Start: telop.c PANIM_205, arg 32
    12: [(206, 32)],          # Mission Failed
    13: [(205, 32)],          # Mission Completed
    20: [(4, 0)],             # Main menu: status_page.c PANIM_4
    21: [(62, 0), (63, 0)],   # ExSkill menu: both running together
    22: [(64, 0), (68, 0)],   # Misc menu / keyconfig: 64 + 68
    23: [(81, 0)],            # Elf menu: 81 continuous
    125: [(273, 0)],          # Omega Zero cutscene
    128: [(214, 0)],          # Ciel minigame BG
}
# bg_map 的特别项：
#   129 = MINIGAME_CIEL_BG（只有 tilemap，图块用 128 的）
#   130~133 = 开场隧道动画（4 张 tilemap，图块 = ANIM1(0..511) + ANIM2(512..1021) 拼起来）
BG_GFX_COMBINE = {129: (128, None), 130: (130, None), 131: (130, [131]),
                  132: (130, [131]), 133: (130, [131]),
                  # 只有 tilemap 没有图形（或图形是空壳）的项：按反编译里 load 时用的图形取 tiles/调色板（bg.h 注释）
                  5: (3, None),     # BG_TITLE_PRESS_START：「スタートボタンをおしてください」, 用 BG_TITLE_ZERO 的图块
                  6: (22, None),    # BG_MINIGAME_SELECT：ミニゲーム選択画面, 用 BG_MISC_MENU 的图块（intro.c + PANIM_64）
                  7: (22, None),    # BG_MENU_FRAME：菜单框（未使用）, BG_MISC_MENU
                  8: (2, None),     # BG_TITLE_SCREEN_LOGO：标题 logo（8bpp）, 用 BG_TITLE_SCREEN 的图块
                  100: (22, None),  # BG_RESULT：リザルト画面, BG_MISC_MENU
                  101: (22, None),  # BG_SECRET_DISK：シークレットディスク画面, BG_MISC_MENU
                  103: (102, None)}  # BG_GAMEOVER_KATAKANA：ゲームオーバー画面のカタカナ, BG_GAMEOVER_PATTERN
# 32 格宽但不能按 240 裁的 tilemap：
#   112~127 = 过场 CG 1枚絵（BG_CS_*）——整张 256 宽都是画面，例如 113 OMEGASHIP 内容横跨 0..256、
#             120 WEIL_SPEECH 横跨 0..256，之前裁 240 会丢掉右侧 16px；
#   129 = BG_MINIGAME_CIEL_BG（ciel.c 的 CielMinigame_Update 里 BG2HOFS/BG2VOFS 按 bgScroll 逐帧滚动，
#             32×32 整张 256 宽都会露出；它的「图形」gGraphic_OpeningAnim0 是 size=0 的空壳，
#             真正图块来自 128 gGraphic_MinigameCiel，调色板用 128 的 3 个 bank（dst=2），
#             map 里所有格 palette 都写 3 → 第二组颜色）
BG_SCROLL_MAPS = set(range(112, 128)) | {129}


# telop.c 的 MISSION START / FAILED / COMPLETED（gBgGraphics 第 11/12/13 项）：
#   tilemap = sMissionTilemaps[3][128]（ROM 0x36DCC0，32x4，画在 BG0 第 8~11 行，屏幕 y=64..96）
#   Telop_UpdateMission / Telop_DrawMission 的阶段（每 tick 都 StepPaletteAnimation）：
#     0 滑入 38 tick：每扫描线按 sTelopLineDelays 从左右交替滑入（偶数 delay 从右、奇数从左，24px/帧）
#     1 停住 39 tick：静态；StartPaletteAnimation(PANIM_205/206, 32) 从这里开始步进
#     2 倾斜 25 tick：每扫描线 hofs = i/3 - 4
#     3 倾斜滑出 33 tick：x = min(work*12, 255)，奇数行 +x、偶数行 -x，再加 i/3 - 4，之后消失
#   滑入/滑出是 HBlank 逐行改 BG0HOFS（raster DMA），不是换图块；BG0 是 512x512，±255 正好出屏。
MISSION_TILEMAP = 0x36DCC0
MISSION_PANIM = {11: 205, 12: 206, 13: 205}
TELOP_LINE_DELAYS = (22, 5, 25, 8, 17, 0, 15, 4, 13, 2, 11, 24, 3, 18, 7, 20, 1, 12, 9, 16, 6, 21, 14, 23, 10, 19)


def _mission_band(rom, k, pal):
    """sMissionTilemaps[k-11] 画成 256x32 的横幅（32 格宽 x 4 格高，不裁边）。"""
    d0 = MISSION_TILEMAP + (k - 11) * 256
    g = rom._gfx_entry(BG_TABLE + k * 20)
    if g is None:
        return None
    tiles = g['tiles']
    tbase = g.get('tile', 0)
    img = Image.new('RGBA', (32 * 8, 4 * 8), (0, 0, 0, 0))
    px = img.load()
    for ty in range(4):
        for tx in range(32):
            ent = rom.u16(d0 + (ty * 32 + tx) * 2)
            lt = (ent & 0x3FF) - tbase
            if lt < 0:
                continue
            o = lt * 32
            if o + 32 > len(tiles):
                continue
            hf = (ent >> 10) & 1
            vf = (ent >> 11) & 1
            for yy in range(8):
                for xx in range(8):
                    b = tiles[o + yy * 4 + xx // 2]
                    v = (b & 0xF) if xx % 2 == 0 else (b >> 4)
                    if v == 0 or v >= len(pal):
                        continue
                    px[tx * 8 + (7 - xx if hf else xx), ty * 8 + (7 - yy if vf else yy)] = pal[v]
    return img


def _mission_hofs(mode, work):
    """该 tick 的 26 条扫描线（文字 26px 高）BG0HOFS；静态阶段返回 None。"""
    if mode == 0:
        out = []
        for i in range(26):
            dd = TELOP_LINE_DELAYS[i]
            if work < dd:
                x = 0xFF
            else:
                x = 0xFF - (work - dd) * 24
                if x < 0:
                    x = 0
                if not (dd & 1):
                    x = -x
            out.append(x)
        return out
    if mode == 2:
        return [i // 3 - 4 for i in range(26)]
    if mode == 3:
        x = min(work * 12, 0xFF)
        return [(x if i & 1 else -x) + i // 3 - 4 for i in range(26)]
    return None


def _mission_shift(band, hofs, out_w=240):
    W, H = band.size
    out = Image.new('RGBA', (out_w, H), (0, 0, 0, 0))
    sp = band.load()
    dp = out.load()
    for y in range(H):
        h = hofs[y] if (hofs is not None and y < len(hofs)) else 0
        for x in range(out_w):
            mx = x + h
            if 0 <= mx < W:
                dp[x, y] = sp[mx, y]
    return out


def _mission_frames(rom, k):
    """MISSION 字幕的完整动画帧（240x32，按播放顺序，去掉连续重复帧）。"""
    base_pal = palette_of_entry(rom, BG_TABLE, k)
    pi = panim_load(rom, MISSION_PANIM.get(k))
    if not base_pal or not pi:
        return []
    seq = pi['script'] or [(f, 1) for f in range(len(pi['colors']))]
    tl = _panim_states_timeline(seq, 39 + 25 + 33)

    def pal_at(fi):
        p = list(base_pal)
        for j, c in enumerate(pi['colors'][fi]):
            i = pi['start'] + j
            if 0 <= i < len(p):
                p[i] = _u16_rgba(c)
        return p

    base_band = _mission_band(rom, k, base_pal)
    if base_band is None:
        return []
    frames = []
    last = None

    def push(im):
        nonlocal last
        sig = im.tobytes()
        if sig == last:
            return
        last = sig
        frames.append(im)

    for w in range(1, 39):                      # mode 0 滑入
        push(_mission_shift(base_band, _mission_hofs(0, w)))
    for t in range(39):                          # mode 1 停住 + 调色板动画
        push(_mission_shift(_mission_band(rom, k, pal_at(tl[t])), None))
    for t in range(25):                          # mode 2 倾斜
        push(_mission_shift(_mission_band(rom, k, pal_at(tl[39 + t])), _mission_hofs(2, 0)))
    for w in range(33):                          # mode 3 滑出
        push(_mission_shift(_mission_band(rom, k, pal_at(tl[64 + w])), _mission_hofs(3, w)))
    return frames


def export_bg_maps(rom, out_dir, log=print, limit=400):
    os.makedirs(out_dir, exist_ok=True)
    made = 0
    covered = set()
    for k in range(limit):
        e = BG_MAP_TABLE + k * 4
        if e + 4 > rom.n:
            break
        t = e + rom.u32(e)
        if not (0 <= t < rom.n - 8):
            break
        if rom.u32(t) != 0x00010001 and k not in BG_PANIM:
            continue
        name = LABELS_BG.get('%03d' % k, 'map')
        gx, extra = BG_GFX_COMBINE.get(k, (None, None))
        if gx == -1:
            continue
        gidx = k if gx is None else gx
        base = palette_of_entry(rom, BG_TABLE, gidx)
        dst = rom.data[BG_TABLE + gidx * 20 + 19]
        states = bg_panim_states(rom, BG_PANIM.get(k), base, dst) if k in BG_PANIM else None
        if states:
            if k in MISSION_PANIM:
                # 011/012/013 的滑入 / 倾斜 / 滑出动画（HBlank 逐行改 BG0HOFS）
                frames = _mission_frames(rom, k)
                if frames:
                    adir = os.path.join(out_dir, 'bg_%03d_%s_anim' % (k, safe_name(name)))
                    if os.path.isdir(adir):
                        shutil.rmtree(adir, ignore_errors=True)
                    os.makedirs(adir, exist_ok=True)
                    for n, fr in enumerate(frames):
                        fr.save(os.path.join(adir, 'frame_%02d.png' % n))
            else:
                for i, p in enumerate(states):
                    img = compose_bg_map(rom, k, BG_TABLE, gfx_index=gx, pal_override=p, extra_gfx=extra)
                    if img is None:
                        continue
                    img.save(os.path.join(out_dir, 'bg_%03d_%s_pal%02d.png' % (k, safe_name(name), i)))
                    made += 1
            covered.add(k)
            continue
        img = compose_bg_map(rom, k, BG_TABLE, gfx_index=gx, extra_gfx=extra)
        if img is None:
            continue
        img.save(os.path.join(out_dir, 'bg_%03d_%s.png' % (k, safe_name(name))))
        made += 1
        covered.add(k)
    log('  bg_map: %d' % made)
    return made, covered


# 只有图块集、没有（或拼不出）tilemap 的 UI 图形（gBgGraphics 里单独使用的那几张）
BG_PART_NAMES = {
    10: 'HP_Gauge', 14: 'Warning', 15: 'StageClear', 16: 'GameOver', 17: 'Unk17',
    33: 'ElfCatNurse', 34: 'ElfCatAnimal', 35: 'ElfCatHacker',
    36: 'DiskBlue', 37: 'DiskRed', 39: 'ElfCatNone',
    40: 'ElfTabNurse', 41: 'ElfTabAnimal', 42: 'ElfTabHacker', 43: 'CodeName',
}
# 033~043 这几张图原始美术是窄条（与反编译 graphics/bg/*.png 宽度一致），
# 按 ROM 的 rowsize 排会错位；010~017 则相反，用 rowsize（VRAM 布局）才是对的。
BG_PART_COLS = {
    33: 9, 34: 9, 35: 9, 36: 4, 37: 4, 39: 9,
    40: 8, 41: 8, 42: 8, 43: 8,
}


def _opaque0(pal):
    """调色板 0 号色在这几张 HUD/文字图里是实色（黑/红），不能当透明。"""
    out = [tuple(c) for c in pal]
    if out:
        out[0] = (out[0][0], out[0][1], out[0][2], 255)
    return out


def _gameover_text(rom, g):
    """telop.c 的 GAME OVER 动画：sGameOverTilesMode0[0..9] 逐字打出，
    再 sGameOverTilesMode1[0..4] 抹掉。返回 15 帧 (256×16，第 9/10 行)。
    数组在 ROM 0x36E5B2，每个条目 = x, w, w 个上行图块, w 个下行图块。"""
    base = 0x36E5B2
    tiles = g['tiles']
    pal = g.get('pal')
    if not pal or base + 520 >= rom.n or len(tiles) < 118 * 32:
        return []
    mode0 = (0, 6, 16, 28, 44, 62, 84, 108, 136, 164)
    mode1 = (136, 108, 192, 220, 252)
    rows = [[0] * 32, [0] * 32]

    def apply(ofs):
        o = base + ofs
        x = rom.data[o]
        w = rom.data[o + 1]
        if not (1 <= w <= 32):
            return
        for i in range(w):
            if 0 <= x + i < 32:
                rows[0][x + i] = rom.data[o + 2 + i]
                rows[1][x + i] = rom.data[o + 2 + w + i]

    frames = []
    for ofs in list(mode0) + list(mode1):
        apply(ofs)
        img = Image.new('RGBA', (256, 16), (0, 0, 0, 0))
        px = img.load()
        for r in range(2):
            for x in range(32):
                t = rows[r][x]
                o2 = t * 32
                if o2 + 32 > len(tiles):
                    continue
                for yy in range(8):
                    for xx in range(8):
                        b = tiles[o2 + yy * 4 + xx // 2]
                        v = (b & 0xF) if xx % 2 == 0 else (b >> 4)
                        if v:
                            px[x * 8 + xx, r * 8 + yy] = pal[v]
        frames.append(img)
    return frames


# telop.c 的 WARNING 标题（BG_MISSION_START + TELOP_WARNING = gBgGraphics 第 14 项）：
#   sWarningFrames[13]（ROM 0x36DFC0..，每项 = x, w + 6 行 x w 个图块），画在 BG0 第 7~12 行；
#     0~5 文字从左往右出现，6 完整，7~12 从左边消失
#   sWarningBars[26][13]（ROM 0x36E460），画在 BG0 第 13/14 行：中心向两侧展开；
#     左半 13 格用 hflip（第 14 行再 vflip），右半用 bars[12-i] 镜像
#   图头号 = 0x1200 | 值（tile 512 + 值，调色板 bank 1），正好是第 14 项的 tileId=512 / dst=1；
#   文字与横带都在 BG0 列 2..27，合起来 26 格宽 = 208px、8 格高 = 64px
WARNING_FRAMES = (0x36DFC0, 0x36DFE0, 0x36E012, 0x36E05C, 0x36E0BE, 0x36E12C,
                  0x36E1B2, 0x36E250, 0x36E2D6, 0x36E344, 0x36E3A0, 0x36E3DE, 0x36E410)
WARNING_BARS = 0x36E460


def _blit_tile8(px, dx, dy, tiles, t, pal, hf=False, vf=False):
    """把 4bpp 图块 t 画到 px 的 (dx,dy) 8x8 位置（可翻转），0 号色透明。"""
    o = t * 32
    if t < 0 or o + 32 > len(tiles):
        return
    for yy in range(8):
        for xx in range(8):
            b = tiles[o + yy * 4 + xx // 2]
            v = (b & 0xF) if xx % 2 == 0 else (b >> 4)
            if v and v < len(pal):
                px[dx + (7 - xx if hf else xx), dy + (7 - yy if vf else yy)] = pal[v]


def _warning_frames(rom, g):
    """WARNING 标题：返回 (完整横幅 208x64, 65 帧动画列表)，帧为游戏播放顺序。
    BG0 缓冲每帧转完就被清成 backdrop（gfx.c 的 EnableBG0 / doGraphicTransferTasks），
    telop 每帧只画它写的那几格，所以「没写」= 消失。Telop_UpdateWarning 的 5 个阶段：
      文字 0~6（各 4 帧，无横带）→ 文字 6 + 横带 0~25 → 停 64 帧 →
      文字 7~12 + 横带 25（各 4 帧）→ 只画横带 25~0（文字立刻消失）
    去重后 7 + 26 + 6 + 26 = 65 帧。"""
    tiles = g['tiles']
    pal = g.get('pal')
    if not pal or len(tiles) < 26 * 32 or WARNING_BARS + 26 * 13 > rom.n:
        return None, []
    pal = _opaque0(pal)
    W, H = 26 * 8, 8 * 8

    def text_layer(addr):
        x, w = rom.data[addr], rom.data[addr + 1]
        im = Image.new('RGBA', (W, H), (0, 0, 0, 0))
        px = im.load()
        for i in range(6):
            for j in range(w):
                _blit_tile8(px, (x - 2 + j) * 8, i * 8, tiles, rom.data[addr + 2 + i * w + j], pal)
        return im

    def bar_layer(k):
        im = Image.new('RGBA', (W, H), (0, 0, 0, 0))
        px = im.load()
        o = WARNING_BARS + k * 13
        for i in range(13):
            t = rom.data[o + i]
            _blit_tile8(px, i * 8, 6 * 8, tiles, t, pal, hf=True)
            _blit_tile8(px, i * 8, 7 * 8, tiles, t, pal, hf=True, vf=True)
            t = rom.data[o + 12 - i]
            _blit_tile8(px, (13 + i) * 8, 6 * 8, tiles, t, pal)
            _blit_tile8(px, (13 + i) * 8, 7 * 8, tiles, t, pal, vf=True)
        return im

    txt = [text_layer(a) for a in WARNING_FRAMES]
    bars = [bar_layer(k) for k in range(26)]
    full = txt[6].copy()
    full.alpha_composite(bars[25])
    frames = list(txt[0:7])
    for k in range(26):
        im = txt[6].copy()
        im.alpha_composite(bars[k])
        frames.append(im)
    for n in range(7, 13):
        im = txt[n].copy()
        im.alpha_composite(bars[25])
        frames.append(im)
    # mode 4：文字不重画（并且 BG0 每帧被清），只剩横带 25 -> 0
    for k in range(25, -1, -1):
        frames.append(bars[k])
    return full, frames


def _tile_strip(tiles, idx, w, h, pal):
    """把图块号列表按 w 列排成 w*8 x h*8 的图。"""
    im = Image.new('RGBA', (w * 8, h * 8), (0, 0, 0, 0))
    px = im.load()
    for k, t in enumerate(idx):
        _blit_tile8(px, (k % w) * 8, (k // w) * 8, tiles, t, pal)
    return im


def _stage_clear_text(g):
    """BG_STAGE_CLEAR(15)：反编译里没有任何代码/脚本引用这张图（gBgMapOffsets[15] 也是 dummy），
    但 82 个图块按内容能拆成三种写法：
      A 图块 1..15  + 31..45 = 120x16 斜体 STAGE CLEAR（蓝描边 #003973）
      B 图块 16..30 + 46..60 = 120x16 同字形（紫描边 #52007B，与 A 交替闪）
      C 图块 61..81 = 168x8 单行小号 STAGE CLEAR
    返回 [(名字, Image), ...]"""
    tiles = g['tiles']
    pal = g.get('pal')
    if not pal or len(tiles) < 82 * 32:
        return []
    pal = _opaque0(pal)
    out = [
        ('StageClear_A_blue_120x16', _tile_strip(tiles, list(range(1, 16)) + list(range(31, 46)), 15, 2, pal)),
        ('StageClear_B_purple_120x16', _tile_strip(tiles, list(range(16, 31)) + list(range(46, 61)), 15, 2, pal)),
        ('StageClear_C_small_168x8', _tile_strip(tiles, list(range(61, 82)), 21, 1, pal)),
    ]
    return out


# ---- HUD（BG_HP_GAUGE = gBgGraphics[10] = gGraphic_HUD，190 个 4bpp tile）----
# 规律来源：src/bg0/hud.c（HUD_DrawHPAndWeapons / HUD_DrawBossHP）、src/player.c、src/score.h、
# include/constants/miscs.h。hud.c 写 BGMAP_PAIR 用 0x1200 + 局部号（CHAR_BASE(0) 的 tile 编号），
# 这里统一用局部号（= 0x12xx - 0x1200，0..189），注释里写回原 0x12xx 方便对照。
HUD_RANK_LETTERS = 'FEDCBAS'                        # score.h RANK_F=0..RANK_S=6 → 0x1204+rank（local 4..10）
HUD_WEAPON_NAMES = ('buster', 'saber', 'rod', 'shield')  # WeaponIDu8 0..3
HUD_ELEMENTS = ((0, 'none'), (1, 'thunder'), (2, 'flame'), (3, 'ice'))  # miscs.h ELEMENT_*


def _hud_ofs(element):
    """属性色 tile 偏移：hud.c 的 ofs = (element&1)*TILE_PAIR(8,8) + (element&2)*TILE_PAIR(0x30,0x30)。
    none 0 / thunder(+8) / flame(+0x30) / ice(+0x38)。"""
    return (element & 1) * 8 + (element & 2) * 0x30


def _hud_tile(tiles, pal, t):
    """取 HUD 的局部图块 t 为 8×8 RGBA（透明底，越界/空块返回全透明）。"""
    im = Image.new('RGBA', (8, 8), (0, 0, 0, 0))
    _blit_tile8(im.load(), 0, 0, tiles, t, pal)
    return im


def _hud_screen_image(g, pal, maxhp=16, hp=None, main=1, sub=2, element=0, rank=0):
    """按 src/bg0/hud.c 的 HUD_DrawHPAndWeapons 布局拼一张 HUD 整图（32×20 格，输出按内容裁 bbox，透明底）。
      (x=0) 行 10/11 = HP 横条 pair 0x120B/0C、0x122B/2C；
      行 12..15 = 主/副武器 16×16 图标：上格 0x120D/0E+2w+ofs，下格主武器 0x124D/4E+2w+ofs，
        副武器（或 main==sub 时的同武器）0x122D/2E+2w+ofs，均 + ofs = _hud_ofs(element)；
      列 0 自下（行 9）往上 = HP 格：满 0x1220/21 空 0x12A0/A1（hp>maxhp 时用双倍色 0x1222/23、0x12A2/A3），
        半格 = 空 -(hp&3)*0x20；格数 maxhp//4；
      再上 1 行 = 顶盖 (0x1200,0x1201)；列 2 三格（行 y / y-1 / y-2）= 0x122A / 0x1204+rank / 0x124A。
    样例默认：HP 满、main=saber、sub=rod、rank F、无属性。"""
    tiles = g['tiles']
    W, H = 32, 20
    grid = [-1] * (W * H)           # 局部 tile 号，-1 = 空

    def pair(x, y, l, r):
        grid[y * W + x] = l
        grid[y * W + x + 1] = r

    ofs = _hud_ofs(element)
    pair(0, 10, 0x0B, 0x0C)
    pair(0, 11, 0x2B, 0x2C)
    pair(0, 12, 0x0D + 2 * main + ofs, 0x0E + 2 * main + ofs)
    if main == sub:
        pair(0, 13, 0x2D + 2 * main + ofs, 0x2E + 2 * main + ofs)
    else:
        pair(0, 13, 0x4D + 2 * main + ofs, 0x4E + 2 * main + ofs)
        pair(0, 14, 0x0D + 2 * sub + ofs, 0x0E + 2 * sub + ofs)
        pair(0, 15, 0x2D + 2 * sub + ofs, 0x2E + 2 * sub + ofs)

    if hp is None:
        hp = maxhp
    full, empty = (0x22, 0xA2) if hp > maxhp else (0x20, 0xA0)   # 双倍 / 普通配色
    h = hp - maxhp if hp > maxhp else hp
    y = 9
    for i in range(0, maxhp, 4):
        if i + 4 <= h:
            pair(0, y, full, full + 1)
        elif i > h:
            pair(0, y, empty, empty + 1)
        else:
            d = (h & 3) * 0x20         # 半格 = 空色 − (hp&3)*0x20
            pair(0, y, empty - d, empty + 1 - d)
        y -= 1
    pair(0, y, 0x00, 0x01)
    grid[y * W + 2] = 0x2A
    grid[(y - 1) * W + 2] = 0x04 + rank
    grid[(y - 2) * W + 2] = 0x4A

    img = Image.new('RGBA', (W * 8, H * 8), (0, 0, 0, 0))
    px = img.load()
    for i, t in enumerate(grid):
        if t >= 0:
            _blit_tile8(px, (i % W) * 8, (i // W) * 8, tiles, t, pal)
    bbox = img.getchannel('A').getbbox()
    return None if bbox is None else img.crop(bbox)


def export_bg_parts(rom, out_dir, covered, default_pal, log=print):
    """导出 gBgGraphics 里没被 bg_map 用到的独立图形（HUD/称号/精灵图标等），
    以及零3D的 9 张预渲染帧已由 zero3d 输出，这里跳过。"""
    os.makedirs(out_dir, exist_ok=True)
    made = 0
    for k in range(140):
        p = BG_TABLE + k * 20
        if p + 20 > rom.n:
            break
        if (rom.u32(p + 4) & 0x3FFFFF) == 0:
            continue
        g = rom._gfx_entry(p)
        if g is None:
            continue
        if k in covered or (24 <= k <= 32):
            continue
        pal = palette_of_entry(rom, BG_TABLE, k)
        if pal and g['bpp'] == 8:
            full = [(0, 0, 0, 0)] * 256
            base = rom.data[p + 19] * 16
            for i, c in enumerate(pal):
                if base + i < 256:
                    full[base + i] = c
            pal = full
        g['pal'] = pal
        img = None
        if k == 10:
            # HUD：按 hud.c 的 HUD_DrawHPAndWeapons 布局拼一张完整 HUD（样例：HP 满、main=saber、sub=rod、rank F、无属性）
            img = _hud_screen_image(g, pal or default_pal)
        elif k == 14:
            # 014 只出动画（014_Warning_anim/），不再单独出一张 014_Warning.png
            full, frames = _warning_frames(rom, g)
            if full is not None:
                adir = os.path.join(out_dir, 'bg_014_Warning_anim')
                if os.path.isdir(adir):
                    shutil.rmtree(adir, ignore_errors=True)
                os.makedirs(adir, exist_ok=True)
                for n, fr in enumerate(frames):
                    fr.save(os.path.join(adir, 'frame_%02d.png' % n))
            continue
        elif k == 15:
            variants = _stage_clear_text(g)
            if variants:
                img = variants[0][1]
                # 紫描边版（与蓝版同字形，可交替闪）
                variants[1][1].save(os.path.join(out_dir, 'bg_015_StageClear_purple.png'))
        elif k == 16:
            # 016 只出动画（016_GameOver_anim/），不再单独出一张 016_GameOver.png
            frames = _gameover_text(rom, g)
            if frames:
                adir = os.path.join(out_dir, 'bg_016_GameOver_anim')
                if os.path.isdir(adir):
                    shutil.rmtree(adir, ignore_errors=True)
                os.makedirs(adir, exist_ok=True)
                for n, fr in enumerate(frames):
                    fr.save(os.path.join(adir, 'frame_%02d.png' % n))
            continue
        if img is None:
            img = tiles_preview(g['tiles'], g['bpp'], pal or default_pal,
                                BG_PART_COLS.get(k, 0) * 8 if k in BG_PART_COLS else g.get('row', 0))
        if img is None:
            continue
        name = BG_PART_NAMES.get(k, LABELS_BG.get('%03d' % k, 'part'))
        img.save(os.path.join(out_dir, 'bg_%03d_%s.png' % (k, safe_name(name))))
        made += 1
        # 010（gGraphic_HUD）：只输出 010_HP_Gauge.png 和 4 种属性色的整图样例。
        # 单件拆分规律（rank 字母 / LV 方块 / 武器图标 4 色 / HP 格 / boss 血条等）见 _hud_parts 的注释，不再生成单件文件。
        if k == 10 and img is not None:
            # 4 种属性色（none/thunder/flame/ice）的 HUD 整图样例；无属性那张就是 img，不用重拼
            for e, ename in HUD_ELEMENTS:
                v = img if e == 0 else _hud_screen_image(g, pal or default_pal, element=e)
                if v is not None:
                    v.save(os.path.join(out_dir, 'bg_%03d_%s_elem_%s.png' % (k, safe_name(name), ename)))
    log('  bg parts: %d' % made)
    return made


# ---- 字体（text.c）：sFontTall / sFontJIS / sFontBig 都是裸 4bpp 数据，不在表里 ----
FONT_TALL = 0x0FF17C     # 8x16 主字体，26 行 x 16 字（0x6800 字节）
FONT_JIS = 0x10597C      # 8x8 JIS 字体，ASCII 0x20..0x5F + 假名，16x8 = 128 格
FONT_BIG_PAL = 0x10697C  # sFontBigPal，6 套 16 色调色板
FONT_BIG = 0x106A3C      # 16x16 大字，15 行 x 16 字（0x7800 字节）
FONT_PAL = 0x0FF15C      # sBGP0（sFontTall / sFontJIS 用）


def _font_pal(rom, addr, n=16):
    pal = []
    for i in range(n):
        v = rom.u16(addr + i * 2)
        pal.append(((v & 31) * 255 // 31, ((v >> 5) & 31) * 255 // 31,
                    ((v >> 10) & 31) * 255 // 31, 0 if i == 0 else 255))
    return pal


def export_fonts(rom, out_dir, log=print):
    """把三套字体按字面排成图（透明底）"""
    os.makedirs(out_dir, exist_ok=True)
    made = 0
    pal = _font_pal(rom, FONT_PAL)

    def put_tile(px, data, off, dx, dy):
        for yy in range(8):
            for xx in range(8):
                b = data[off + yy * 4 + xx // 2]
                v = (b & 0xF) if xx % 2 == 0 else (b >> 4)
                if v and v < len(pal):
                    px[dx + xx, dy + yy] = pal[v]

    # tall：每行 1024 字节 = 上半 16 格(512B) + 下半 16 格(512B)
    rows = 26
    img = Image.new('RGBA', (16 * 8, rows * 16), (0, 0, 0, 0))
    px = img.load()
    for r in range(rows):
        base = FONT_TALL + r * 1024
        for c in range(16):
            put_tile(px, rom.data, base + c * 32, c * 8, r * 16)
            put_tile(px, rom.data, base + 512 + c * 32, c * 8, r * 16 + 8)
    img.save(os.path.join(out_dir, 'font_tall.png'))
    made += 1

    # jis：16 列 x 8 行的 8x8 图块
    img = Image.new('RGBA', (16 * 8, 8 * 8), (0, 0, 0, 0))
    px = img.load()
    for t in range(128):
        put_tile(px, rom.data, FONT_JIS + t * 32, (t % 16) * 8, (t // 16) * 8)
    img.save(os.path.join(out_dir, 'font_jis.png'))
    made += 1

    # big：每行 2048 字节 = 上半 16x2 格(1024B) + 下半 16x2 格(1024B)，调色板用第一套
    pal = _font_pal(rom, FONT_BIG_PAL)
    rows = 15
    img = Image.new('RGBA', (16 * 16, rows * 16), (0, 0, 0, 0))
    px = img.load()
    for r in range(rows):
        base = FONT_BIG + r * 2048
        for c in range(16):
            put_tile(px, rom.data, base + c * 64, c * 16, r * 16)
            put_tile(px, rom.data, base + c * 64 + 32, c * 16 + 8, r * 16)
            put_tile(px, rom.data, base + 1024 + c * 64, c * 16, r * 16 + 8)
            put_tile(px, rom.data, base + 1024 + c * 64 + 32, c * 16 + 8, r * 16 + 8)
    # 紧凑版 font_big.png：sFontBig 是按字码定位的（154 个字形散在 240 格里，中间全是空洞，看着不整齐），
    # 只把有字形的按字码顺序 16 个一行紧凑排开
    cells = []
    for r in range(rows):
        for c in range(16):
            cell = img.crop((c * 16, r * 16, c * 16 + 16, r * 16 + 16))
            if any(p[0] or p[1] or p[2] for p in cell.getdata()):
                cells.append(cell)
    crows = (len(cells) + 15) // 16
    cimg = Image.new('RGBA', (16 * 16, crows * 16), (0, 0, 0, 0))
    for i, cell in enumerate(cells):
        cimg.paste(cell, ((i % 16) * 16, (i // 16) * 16))
    cimg.save(os.path.join(out_dir, 'font_big.png'))
    made += 1
    log('  fonts: %d' % made)
    return made


_STAGE_GFX_MEMO = {}


def _stage_gfx(rom, addr):
    """读舞台图块集的一项 ColorGraphic（20 字节：graphic + palette）— 按地址记忆化。"""
    v = _STAGE_GFX_MEMO.get(addr, _GFX_MISS)
    if v is _GFX_MISS:
        g = rom._gfx_entry(addr)
        if g is None:
            _STAGE_GFX_MEMO[addr] = None
            return None
        pa = addr + 12 + rom.u32(addr + 12)
        psz = rom.u16(addr + 16)
        g['dst'] = rom.data[addr + 19] if addr + 19 < rom.n else 0
        g['pal'] = None
        if 0 <= pa < rom.n - 1024 and 16 <= psz <= 256 and psz % 2 == 0:
            g['pal'] = rom.palette_n(pa, psz)
        g['nib'] = _nibble_tiles(g) if g.get('bpp', 4) == 4 and len(g['tiles']) >= 32 else None
        _STAGE_GFX_MEMO[addr] = g
        v = g
    if v is None:
        return None
    return dict(v)


def _stage_pair_score(ents, A, B):
    """图块号落在图块集内、且 tilemap 的 16 色 bank 被该图块集的调色板覆盖"""
    na = len(A['tiles']) // 32 if A else 0
    nb = len(B['tiles']) // 32 if B else 0
    ar = (A['dst'] * 16, A['dst'] * 16 + len(A['pal'])) if A and A['pal'] else (0, 0)
    br = (B['dst'] * 16, B['dst'] * 16 + len(B['pal'])) if B and B['pal'] else (0, 0)
    ok = 0
    bank_ok = 0
    for ent in ents:
        tile = ent & 0x3FF
        bank = (ent >> 12) & 0xF
        n, r = (na, ar) if tile < 512 else (nb, br)
        lt = tile if tile < 512 else tile - 512
        if lt < n:
            ok += 1
            if r[0] <= bank * 16 < r[1]:
                bank_ok += 1
    return ok * 1000 + bank_ok


# 个别层的图块集从 tilemap 本身分不出来（多套图块集都能泛下），按反编译里
# sAnatreForestTilesetOffset 的 0x23（tileset[0]=2, tileset[1]=3）固定。
STAGE_BG_PAIR = {
    # 来自反编译：加载该 bg map 的 layer 例程下标 → chunkBehavior nibble 出现该下标的格子 → 其 tilesetOffset pair。
    # （map index: (hi, lo) 或 (hi, lo, 'stacked with next')
    40: (0, 1), 41: (0, 1), 42: (3, 4),
    43: (0, 1), 44: (0, 1), 45: (0, 1), 46: (0, 1),
    47: (6, 4), 48: (6, 4), 49: (6, 4), 50: (6, 4),
    51: (6, 4), 52: (6, 4), 53: (6, 4), 54: (6, 4),
    55: (0, 2),
    56: (2, 1), 57: (2, 1),
    58: (1, 2), 59: (1, 2), 60: (1, 2),
    61: (0, 1), 62: (0, 3),
    63: (0, 1), 64: (0, 1), 65: (4, 3),
    66: (0, 2),
    67: (4, 5), 68: (4, 5), 69: (4, 5), 70: (4, 5), 71: (4, 5),
    72: (0, 3), 73: (0, 3), 74: (4, 5), 75: (4, 5), 76: (4, 5),
    77: (0, 6), 78: (0, 5),
    79: (0, 3), 80: (0, 4),
    81: (3, 4), 82: (3, 4), 83: (3, 4), 84: (3, 4),
    85: (3, 4), 86: (3, 4), 87: (3, 4), 88: (3, 4),
    89: (5, 6),
    90: (4, 3), 91: (4, 3), 92: (4, 3), 93: (4, 3),
    94: (0, 2), 95: (0, 2), 96: (0, 2),
    97: (0, 1), 98: (0, 1),
    106: (2, 1), 107: (2, 1), 108: (2, 1),
}


def compose_stage_map(rom, map_index, stage, pal_fix=None):
    """舞台背景层：tilemap 的图块来自该场景的图块集（tile<512 用 tileset[0]，
    >=512 用 tileset[1]）。同一个场景有多套图块集，按“图块号能放下 + 调色板 bank
    能覆盖”挑最合适的一套。pal_fix(pal, dst) -> pal 用于叠调色板动画帧。"""
    e = BG_MAP_TABLE + map_index * 4
    if e + 4 > rom.n:
        return None
    t = e + rom.u32(e)
    if not (0 <= t < rom.n - 8) or rom.u32(t) != 0x00010001:
        return None
    w, h = rom.u16(t + 4), rom.u16(t + 6)
    if not (1 <= w <= 64 and 1 <= h <= 64):
        return None
    d = t + 8
    addrs = dict(STAGE_TILESET_ADDRS).get(stage) or []
    gfx = [_stage_gfx(rom, a) for a in addrs]
    if pal_fix:
        for g in gfx:
            if g and g.get('pal'):
                g['pal'] = pal_fix(g['pal'], g.get('dst', 0))
    ents = [rom.u16(d + i * 2) for i in range(w * h)]
    if map_index in STAGE_BG_PAIR:
        ia, ib = STAGE_BG_PAIR[map_index]
        A = gfx[ia] if ia < len(gfx) else None
        B = gfx[ib] if ib < len(gfx) else None
        if A is None:
            return None
    else:
        cands = [g for g in gfx if g]
        if not cands:
            return None
        A_list = [g for g in cands if g['tile'] == 0]
        B_list = [g for g in cands if g['tile'] == 512] or [None]
        best = None
        for A in A_list:
            for B in B_list:
                sc = _stage_pair_score(ents, A, B)
                if best is None or sc > best[0]:
                    best = (sc, A, B)
        if best is None:
            return None
        A, B = best[1], best[2]
    full = [(0, 0, 0, 0)] * 256
    for g in (A, B):
        if not g or not g['pal']:
            continue
        base = g['dst'] * 16
        for i, c in enumerate(g['pal']):
            if base + i < 256:
                full[base + i] = (c[0], c[1], c[2], 255)
    img = Image.new('RGBA', (w * 8, h * 8), (0, 0, 0, 0))
    px = img.load()
    for i, ent in enumerate(ents):
        tile = ent & 0x3FF
        hf = (ent >> 10) & 1
        vf = (ent >> 11) & 1
        bank = ((ent >> 12) & 0xF) * 16
        g = A if tile < 512 else B
        lt = tile if tile < 512 else tile - 512
        if g is None or lt * 32 + 32 > len(g['tiles']):
            continue
        o = lt * 32
        tx, ty = (i % w) * 8, (i // w) * 8
        for yy in range(8):
            for xx in range(8):
                b = g['tiles'][o + yy * 4 + xx // 2]
                v = (b & 0xF) if xx % 2 == 0 else (b >> 4)
                if not v:
                    continue
                c = full[bank + v]
                if not c[3]:
                    continue
                px[tx + (7 - xx if hf else xx), ty + (7 - yy if vf else yy)] = (c[0], c[1], c[2], 255)
    return img


# 图块动画（gTilesetAnims @ 0x087D5A2C）：每组 = 连续的同 tile/row 条目，每帧是一小条图块（4bpp），
# 运行时用 LOAD_ANIM_TILES 覆盖进 stage 图块集（tile 字段 = 相对 charbase 的图块号，
# 对应 stage 图块集里第 tile 号起的图块）；调色板不改（pal.size=0）。分组同 include/tileset_anims.h。
TILESET_ANIM_TABLE = 0x7D5A2C
TILESET_ANIMS = [
    ('ANIM_LAVA0', 0, 5, 'volcano'), ('ANIM_SPIKE_SCREW', 5, 4, 'volcano'),
    ('ANIM_LAVA_GLASS', 9, 5, 'volcano'), ('ANIM_VOLCANO_14', 14, 4, 'volcano'),
    ('ANIM_ERUPTION', 18, 7, 'volcano'), ('ANIM_LAVA_RIVER', 25, 4, 'volcano'),
    ('ANIM_REPAIR_FACTORY_CONVEYOR', 33, 4, 'factory'), ('ANIM_IRON_SCRAP', 37, 5, 'factory'),
    ('ANIM_MUSHROOM1', 42, 5, 'ruin'), ('ANIM_MUSHROOM2', 47, 4, 'ruin'),
    ('ANIM_MUSHROOM3', 51, 5, 'ruin'), ('ANIM_WOOD56', 56, 2, 'ruin'),
    ('ANIM_CMD_TELEPORTER_EMISSION', 58, 8, 'resistance_base'),
    ('ANIM_ICE_BASE_PIPELINE', 66, 6, 'antarctic'),
    ('ANIM_ELEC_LEAKAGE', 72, 6, 'waterside'), ('ANIM_ELECARC', 78, 5, 'waterside'),
    ('ANIM_ELECCAGE', 83, 5, 'waterside'), ('ANIM_PROLOGUE_SNOW', 88, 4, 'snow'),
    ('ANIM_FACTORY92', 92, 1, 'factory'),
    ('ANIM_UNK93', 93, 5, 'plant'), ('ANIM_EFACILITY_CRYSTAL', 98, 3, 'plant'),
    ('ANIM_UNK101', 101, 9, 'plant'), ('ANIM_FAN', 110, 2, 'plant'),
    ('ANIM_ELEC_METER', 112, 4, 'plant'), ('ANIM_EFACILITY_LIQUID', 116, 8, 'plant'),
    ('ANIM_EFACILITY124', 124, 4, 'plant'),
    ('ANIM_MISSILE_CONVEYOR', 128, 8, 'missile'), ('ANIM_MISSILE_CONSOLE', 136, 4, 'missile'),
    ('ANIM_BEACON_LIGHT', 140, 8, 'missile'), ('ANIM_BUILDING_SMOKE', 148, 5, 'missile'),
    ('ANIM_GELEVATOR_PF', 153, 5, 'elevator'),
    ('ANIM_ANATRE_SPHERE', 158, 3, 'forest'),
    ('ANIM_OCEAN_AQUARIUM', 161, 8, 'waterside'),
    ('ANIM_PROPELLER_PUMP', 169, 3, 'waterside'),
    ('ANIM_ELECCAGE2', 172, 5, 'weil_labo'),
]


# tileset_anims.h 注释里指明覆盖哪套图块集的动画（stage key, 该 stage 图块集列表下标）
TILESET_ANIM_TS = {
    'ANIM_LAVA_GLASS': 4,        # VolcanoTileset4
    'ANIM_UNK101': 4,            # PlantTileset4
    'ANIM_BUILDING_SMOKE': 6,    # MissileTileset6
    'ANIM_GELEVATOR_PF': 2,      # ElevatorTileset2
    'ANIM_ANATRE_SPHERE': 2,     # ForestTileset2
    'ANIM_OCEAN_AQUARIUM': 2,    # WatersideTileset2
    'ANIM_PROPELLER_PUMP': 2,    # WatersideTileset2
    'ANIM_ELECCAGE2': 2,         # WeilLaboTileset2
    # —— 从 decomp map_def.c 里 LOAD_ANIM_TILES 所在的 TILESET_IDX(n)==k 条件取（权威）——
    'ANIM_LAVA0': 0,             # Volcano_Draw: TILESET_IDX(0)==0（也有 ==3 的一份）
    'ANIM_SPIKE_SCREW': 2,       # Volcano_Draw: TILESET_IDX(1)==2
    'ANIM_VOLCANO_14': 4,        # Volcano_Draw: TILESET_IDX(1)==4
    'ANIM_LAVA_RIVER': 5,        # Volcano_Draw: TILESET_IDX(0)==5
    'ANIM_MUSHROOM1': 0,         # OldResidential_Draw: TILESET_IDX(0)==0
    'ANIM_MUSHROOM2': 0,         # 同上
    'ANIM_MUSHROOM3': 0,         # 同上
    'ANIM_WOOD56': 0,            # 同上
    'ANIM_ELEC_LEAKAGE': 4,      # SunkenLibrary_Draw: TILESET_IDX(0)==4
    # SunkenLibrary_Layer3Draw 无 tileset 条件；图块在 sunken_library 里只出现在 pair 0x65
    # （tileset0 = waterside ts6）bank 4；不限制的话会被 ocean 的同号静态图块投成 (0,5)
    'ANIM_ELECARC': 6,
    'ANIM_FACTORY92': 4,         # RepairFactory_Draw: TILESET_IDX(1)==4
    'ANIM_UNK93': 4,             # EnergyFacility_Draw: TILESET_IDX(1)==4
    'ANIM_EFACILITY_CRYSTAL': 1, # EnergyFacility_Draw: TILESET_IDX(1)==1
    'ANIM_FAN': 4,               # EnergyFacility_Draw: TILESET_IDX(1)==4
    'ANIM_ELEC_METER': 4,        # EnergyFacility_Draw: TILESET_IDX(1)==4
    'ANIM_EFACILITY_LIQUID': 4,  # EnergyFacility_Draw: TILESET_IDX(1)==4
    'ANIM_EFACILITY124': 4,      # EnergyFacility_Draw: TILESET_IDX(1)==4
    'ANIM_MISSILE_CONSOLE': 0,   # MissileFactory_Draw: TILESET_IDX(0)==0
    'ANIM_MISSILE_CONVEYOR': 1,  # MissileFactory_Draw: TILESET_IDX(1)==1
    'ANIM_BEACON_LIGHT': 3,      # MissileFactory_Draw: TILESET_IDX(0)==3
    # decomp resistance_base/map_def.c ResistanceBase_Layer2Draw 里 LOAD_ANIM_TILES(ANIM_CMD_TELEPORTER_EMISSION)，
    # 图块在 layer2（CM3 (1,2)/(14,1) chunk 4，pair 0x02）用 tileset 0 + bank 5（青绿发光）；
    # 另一处 layer1 (1,8) 的 (5,5) 是同号静态图块，不是这个动画
    'ANIM_CMD_TELEPORTER_EMISSION': 0,
}

# 调色板覆盖（tileset 下标, bank）：按 decomp data/tilesets/misc/<anim>/*.png 的像素颜色
# 逐图块精确匹配反推出来（tile 多重集与颜色全等），比按 chunk 里 tile 号出现次数的众数更准：
# 同一段 tile 号在别的 chunk/别的 tileset 下会当静态图块用，众数会被带偏。
TILESET_ANIM_PAL = {
    'ANIM_SPIKE_SCREW': (2, 9),
    'ANIM_ERUPTION': (1, 10),
    'ANIM_LAVA_RIVER': (5, 3),
    'ANIM_MUSHROOM1': (0, 3),
    'ANIM_MUSHROOM2': (0, 3),
    'ANIM_MUSHROOM3': (0, 3),
    'ANIM_WOOD56': (0, 6),
    'ANIM_ICE_BASE_PIPELINE': (3, 12),
    'ANIM_ELECARC': (4, 3),
    'ANIM_ELECCAGE': (6, 3),
    'ANIM_PROLOGUE_SNOW': (1, 12),
    'ANIM_UNK101': (0, 8),
    'ANIM_ELEC_METER': (0, 7),
    'ANIM_MISSILE_CONVEYOR': (1, 12),
    'ANIM_MISSILE_CONSOLE': (0, 2),
    'ANIM_OCEAN_AQUARIUM': (2, 8),
    'ANIM_ELECCAGE2': (2, 2),
}

# 图块排版覆盖（每行图块数）：默认按 Graphic 的 map2d/rowsize，默认不对的在这里指定
ANIM_LAYOUT = {
    # 屏幕实测（chunk metatile 摆放）：
    #   LAVA_GLASS: 4×3（0..3 / 4..7 / 8..11 → 32×24）
    'ANIM_LAVA_GLASS': 4,
    #   UNK93: 2×2（0 1 / 2 3 → 16×16）
    'ANIM_UNK93': 2,
    #   REPAIR_FACTORY_CONVEYOR: 8×1 条（64×8）
    'ANIM_REPAIR_FACTORY_CONVEYOR': 8,
}

# 后一半图块要交替插到前一半的下一行（已清空：电笼改回 map2d 原始 16 列×4 行 = 128×32）
ANIM_HALF_INTERLEAVE = set()

# 排版后再拼一半的动画（已清空：CMD_TELEPORTER 改用 ANIM_GRID 屏幕网格）
ANIM_HALF_ROT = {}

# 显式拼装网格：按 chunk metatile 在屏幕上的实际摆放（带摆放时用的水平镜像），每格 None 或 (源图块号, hflip)
#   ANIM_EFACILITY124：energy_facility chunk(19,4) cid31（tilesetOffset pair 0x04，hi=0/lo=4 → tileset1=PlantTileset4，
#   metatile bank 12）里的摆放：顶部 2 行 6 格宽（[2h,1h,0h,0,1,2] / [5h,4h,3h,3,4,5]）+ 主体 5 行 4 格宽
#   （6..9 / 10..13×3 / 14..17）+ 下半 5 行是上半各行的水平镜像（9h..6h / 13h..10h×3 / 17h..14h）→ 48x96
ANIM_GRID = {
    'ANIM_EFACILITY124': (
        ((2, 1), (1, 1), (0, 1), (0, 0), (1, 0), (2, 0)),
        ((5, 1), (4, 1), (3, 1), (3, 0), (4, 0), (5, 0)),
        (None, (6, 0), (7, 0), (8, 0), (9, 0), None),
        (None, (10, 0), (11, 0), (12, 0), (13, 0), None),
        (None, (10, 0), (11, 0), (12, 0), (13, 0), None),
        (None, (10, 0), (11, 0), (12, 0), (13, 0), None),
        (None, (14, 0), (15, 0), (16, 0), (17, 0), None),
        (None, (9, 1), (8, 1), (7, 1), (6, 1), None),
        (None, (13, 1), (12, 1), (11, 1), (10, 1), None),
        (None, (13, 1), (12, 1), (11, 1), (10, 1), None),
        (None, (13, 1), (12, 1), (11, 1), (10, 1), None),
        (None, (17, 1), (16, 1), (15, 1), (14, 1), None),
    ),
    # 熔岩浴面：volcano L1 chunk (20,3) cid34（pair 0x02，tileset0=VolcanoTileset0 bank5）的 3 行熔岩面
    # （tile y16..18，x0..29）→ 240×24。x26 那列在 chunk 里是静态图块 592（非动画，原 compose 会把它带进来），
    # 这里按 anim 图块直接拼，x26 留透明。
    'ANIM_LAVA0': (
        tuple(None if i == 26 else ((8, 9, 6, 7)[i % 4],) for i in range(30)),
        tuple(None if i == 26 else ((12, 13, 10, 11)[i % 4],) for i in range(30)),
        tuple(((16, 17, 14, 15)[i % 4],) for i in range(30)),
    ),
    # 冰基地管线：ice_base L3 chunk(27..29,3) cid102 pair 0x03 —— 每个管段 3 格×8 行，
    # 第 3 列是第 1 列的水平镜像（0 1 0h / 2 3 2h / … / 14 15 14h）→ 24×64
    'ANIM_ICE_BASE_PIPELINE': tuple(((2 * k, 0), (2 * k + 1, 0), (2 * k, 1)) for k in range(8)),
    # 电表：energy_facility chunk(5,4) cid11（pair 0x04，lo=4→PlantTileset4，bank 7）
    # 4 个图块散摆成 4×3 → 32×24（空位透明）
    'ANIM_ELEC_METER': (
        (None, None, None, (0, 0)),
        ((2, 0), None, None, (1, 0)),
        (None, None, (3, 0), None),
    ),
    # 火山喷发：volcano L2（ChunkMap2）chunk(6,2) cid78 下半 + chunk(6,3) cid94 上半（pair 0x01，
    # tileset1=VolcanoTileset1 bank10）拼成 4 列×10 行 = 32×80（顶部 3 行只占中间 2 格）
    # 修复工厂机器人 ANIM_FACTORY92：10 个图块在 repair_factory L1 视差层 chunk(29,5) cid54（pair 0x04，
    # tileset1 = FactoryTileset4，bank 10）里摆成 2 列 × 5 行（metatile 列 2..3 × 行 6..8 的右半，每行一对
    # (2k, 2k+1)）→ 16×40；原来按 rowsize=80 排成 1 行 80×8 是错的。
    'ANIM_FACTORY92': tuple(((2 * k, 0), (2 * k + 1, 0)) for k in range(5)),
    'ANIM_ERUPTION': (
        (None, (30, 0), (31, 0), None),
        (None, (28, 0), (29, 0), None),
        (None, (26, 0), (27, 0), None),
        ((22, 0), (23, 0), (24, 0), (25, 0)),
        ((18, 0), (19, 0), (20, 0), (21, 0)),
        ((14, 0), (15, 0), (16, 0), (17, 0)),
        ((10, 0), (11, 0), (12, 0), (13, 0)),
        ((6, 0), (7, 0), (8, 0), (9, 0)),
        ((2, 0), (3, 0), (4, 0), (5, 0)),
        ((0, 0), (1, 0), (1, 1), (0, 1)),
    ),
}


def _stage_anim_pal(rom, stage_key, tile, ntiles, ts_idx=None):
    """调色板：注释指定了 tileset 就用它；否则找该 stage 里能装下 tile..tile+ntiles 的图块集
    （LOAD_ANIM_TILES 不改调色板，pal.size=0）"""
    addrs = dict(STAGE_TILESET_ADDRS).get(stage_key) or []
    if ts_idx is not None and 0 <= ts_idx < len(addrs):
        g = _stage_gfx(rom, addrs[ts_idx])
        if g is not None and g['pal']:
            return g['pal'], g.get('dst', 0)
    for a in addrs:
        g = _stage_gfx(rom, a)
        if g is None or not g['pal']:
            continue
        base = g.get('tile', 0)
        n = len(g['tiles']) // 32
        if base <= tile and tile + ntiles <= base + n:
            return g['pal'], g.get('dst', 0)
    return None, 0


def _stage_anim_bank(rom, stage_key, tile, ntiles):
    """该 anim 的图块号在本 stage 的 bg map 里实际用的调色板 bank（取最多的）；找不到返回 None"""
    c = {}
    for k, st in STAGE_BG_STAGE.items():
        if st != stage_key:
            continue
        e = BG_MAP_TABLE + k * 4
        t = e + rom.u32(e)
        if t + 8 > rom.n or rom.u32(t) != 0x00010001:
            continue
        w, h = rom.u16(t + 4), rom.u16(t + 6)
        if not (1 <= w <= 64 and 1 <= h <= 64):
            continue
        for i in range(w * h):
            en = rom.u16(t + 8 + i * 2)
            tv = en & 0x3FF
            if tile <= tv < tile + ntiles:
                b = (en >> 12) & 0xF
                c[b] = c.get(b, 0) + 1
    if not c:
        return None
    return max(c.items(), key=lambda kv: kv[1])[0]


def _anim_usage(rom, tkey, tile, ntiles, only_idx=None):
    """在共用该 tileset 的所有 stage 的 chunk map 里，统计引用 tile..tile+ntiles 的图块项：
    返回出现最多的 (tileset 下标, 调色板 bank) 组合；没有引用返回 (None, None)。
    图块号 <512 取 pair 高 4 位（tileset[0]），>=512 取低 4 位（tileset[1]）。
    only_idx 给定时只算该 tileset 下标（tileset_anims.h 注释/LOAD_ANIM_TILES 条件指定的那套）：
    同一批 tile 号在别的 tileset 下也有静态图块，不限制会投错。"""
    cnt = {}
    for sid, (name, tk, cms, to, prios, bah, gen, para) in enumerate(STAGE_MAPS):
        if tk != tkey or name == 'stage0':
            continue
        base = STAGE_MAP_TABLE + sid * 12
        tiles_addr = base + rom.u32(base)
        attrs_addr = base + rom.u32(base + 4)
        chunks_addr = base + rom.u32(base + 8)
        nmeta = (attrs_addr - tiles_addr) // 8
        if nmeta <= 0:
            continue
        to0 = to - 0x08000000
        if to0 + 4 > rom.n:
            continue
        tsh, tw, th = rom.data[to0], rom.data[to0 + 2], rom.data[to0 + 3]
        if not (1 <= tw <= 128 and 1 <= th <= 64):
            continue
        for cm in cms:
            c0 = cm - 0x08000000
            if c0 + 4 > rom.n:
                continue
            st, nl, w, h = rom.data[c0], rom.data[c0 + 1], rom.data[c0 + 2], rom.data[c0 + 3]
            if not (1 <= w <= 128 and 1 <= h <= 64 and w <= st <= 128):
                continue
            if c0 + 4 + st * h > rom.n:
                continue
            for cy in range(h):
                tcy = cy if cy < th else th - 1
                for cx in range(w):
                    cid = rom.data[c0 + 4 + cy * st + cx]
                    if cid == nl:
                        continue
                    co = chunks_addr + cid * 300
                    if co + 300 > rom.n:
                        continue
                    tcx = cx if cx < tw else tw - 1
                    pair = rom.data[to0 + 4 + (tcy << tsh) + tcx]
                    hi, lo = pair >> 4, pair & 0xF
                    for mi in range(150):
                        mid = rom.u16(co + mi * 2)
                        if mid >= nmeta:
                            continue
                        mo = tiles_addr + mid * 8
                        if mo + 8 > rom.n:
                            continue
                        for k in range(4):
                            e = rom.u16(mo + k * 2)
                            tv = e & 0x3FF
                            if tile <= tv < tile + ntiles:
                                idx = hi if tv < 512 else lo
                                if only_idx is not None and idx != only_idx:
                                    continue
                                k2 = (idx, (e >> 12) & 0xF)
                                cnt[k2] = cnt.get(k2, 0) + 1
    if not cnt:
        return None, None
    return max(cnt.items(), key=lambda kv: kv[1])[0]


# 有些动画不是一张独立小图，而是盖在关卡整屏背景上的图块（要按 chunk 的位置合成才看得对）：
#   ANIM_BUILDING_SMOKE: missile_factory CM1 (29,1)/(30,1) 两个 chunk（78/79，pair 0x56）的 metatile
#   引用 tile 736..959（224 个图块）；单独排 32x7 图块表看起来对不上，合成后是 480x160 的烟雾柱。
ANIM_COMPOSE = {
    'ANIM_BUILDING_SMOKE': ('missile_factory', (78, 79), 0x56),
    # 指令室传送装置发光：18 个动画图块只负责圆环的斜角发光，中间圆体和四条臂是静态图块
    # （ResistanceBaseTileset0 的 210..223），要按 chunk 合成才完整；再裁出 10×8 tile（x10..19, y12..19）
    # 的区域 = 80×64 的完整环。source chunk = cid 4（L3 chunk(14,1) / (1,2)，pair 0x02）。
    'ANIM_CMD_TELEPORTER_EMISSION': ('resistance_base', (4,), 0x02, (80, 96, 160, 160)),
    # 风扇：32 个动画图块只是扇叶圆盘（883..914 = 4/6/6/6/6/4 宽），外围面板/铆钉是静态图块
    # （PlantTileset4 的 915..944，含左右镜像边）；energy_facility chunk(12,1) cid21 pair 0x04，
    # 12×8 tile（tile x16..27, y10..17 → px 128..224 / 80..144）= 96×64。
    'ANIM_FAN': ('energy_facility', (21,), 0x04, (128, 80, 224, 144)),
    # 熔岩河：volcano L1 chunk (40..44,3) 五块连成熔岩盆地（cid 70..74）+ 下方的竖向熔岩瀑
    # chunk(42,4) cid144（放在 col=2,row=1），pair 0x54（tileset0=VolcanoTileset5，bank3）。
    # 裁出 anim 图块实际占的 1056×304 区域（含瀑布）。
    'ANIM_LAVA_RIVER': ('volcano', (70, 71, 72, 73, 74, (144, 2, 1)), 0x54, (88, 16, 1144, 320)),
    # 导弹工厂传送带：missile_factory L1 chunk (6,5) cid4 pair 0x01（tileset1=MissileTileset1 bank12），
    # 240×96 的弧形传送带。
    'ANIM_MISSILE_CONVEYOR': ('missile_factory', (4,), 0x01, (0, 48, 240, 144)),
    # 能量设施墙壁通风扇：energy_facility L1 chunk (20,2) cid34 pair 0x04（tile 991.. ≥512 → tileset1=PlantTileset4，
    # 但 bank8 落在 tileset0 的调色板区间），两个镜像风扇 112×48。
    'ANIM_UNK101': ('energy_facility', (34,), 0x04, (32, 80, 144, 128)),
}

# ANIM_COMPOSE 结果按 180° 对称再补的额外行数：chunk 底边把物体截断时用
#   ANIM_CMD_TELEPORTER_EMISSION：80×64 里最后一行（对称中心行=4，应对应顶行）被 chunk 底边裁掉，
#   按 180° 对称把顶行翻转补回 → 80×72 的完整发光环
ANIM_COMPOSE_EXT_ROWS = {'ANIM_CMD_TELEPORTER_EMISSION': 1}

# 对象自身的调色板动画（渐隐/变色）：这些 PANIM 的变色像素实测 100% 落在该对象在关卡图里的裁剪框内，
# 所以不单独出调色板文件夹，而是把它的帧并进对象自己的帧（索引按对象帧数等比取 idx = fi * nf // cnt）：
#   ANIM_CMD_TELEPORTER_EMISSION（80×72 发光环，tile 动画 8 帧）← PANIM_107（bank5 色1..14 青绿渐隐 8 帧）
#   ANIM_BUILDING_SMOKE（残骸房 480×160 冒烟 5 帧）← PANIM_210（bank10 色2..7 6 帧）
#   ANIM_EFACILITY124（反应堆开关 48×96，tile 动画 4 帧）← PANIM_195（raw102..111 12 帧）
#   ANIM_EFACILITY_CRYSTAL（能量水晶，tile 动画 3 帧）← PANIM_197（raw202..207 8 帧）
ANIM_OBJECT_PALS = {
    'ANIM_CMD_TELEPORTER_EMISSION': [107],
    'ANIM_BUILDING_SMOKE': [210],
    'ANIM_EFACILITY124': [195],
    'ANIM_EFACILITY_CRYSTAL': [197],
}


def _stage_anim_composed(rom, stage_name, cids, pair, fnib, vmap, pal_ov=None):
    """把动画帧图块替换进指定 chunk 的 metatile，按 chunk 位置拼成图。
    cids 元素 = cid 整数（横向顺序排）或 (cid, col, row)（指定像素列/行块）。
    vmap = {VRAM tile 号: 源图块下标}（map2d 动画按行 stride 32 排，不能当成连续区间）。"""
    sid = None
    for i, tup in enumerate(STAGE_MAPS):
        if tup[0] == stage_name:
            sid, tup = i, tup
            break
    if sid is None:
        return None
    tkey = tup[1]
    base = STAGE_MAP_TABLE + sid * 12
    ta = base + rom.u32(base)
    aa = base + rom.u32(base + 4)
    ca = base + rom.u32(base + 8)
    nmeta = (aa - ta) // 8 if aa > ta else 0
    addrs = dict(STAGE_TILESET_ADDRS).get(tkey) or []
    ts = [_stage_gfx(rom, a) for a in addrs]
    for g in ts:
        if g is not None:
            g['nib'] = _nibble_tiles(g) if g.get('bpp', 4) == 4 and len(g['tiles']) >= 32 else None
    hi, lo = pair >> 4, pair & 0xF
    if lo >= len(ts) or ts[lo] is None:
        return None
    # 屏幕上两个 tileset 的调色板都已载入：bank nibble 落在哪家的 dst..dst+nbanks 区间就用那家；
    # 后载的 ts1(lo) 覆盖先载的 ts0(hi)（与 UpdateStageTileset 一致）。
    palmap = {}
    for _si in (hi, lo):
        if _si < len(ts) and ts[_si] is not None and ts[_si].get('pal'):
            _g = ts[_si]
            _dst = _g.get('dst', 0)
            for _k in range(len(_g['pal']) // 16):
                palmap[_dst + _k] = _g['pal'][_k * 16:_k * 16 + 16]
    if pal_ov:
        for _p, _fi in pal_ov:
            _lo = _p['start_raw']
            for _k, _c in enumerate(_p['colors'][_fi]):
                _raw = _lo + _k
                _bk, _bi = _raw // 16, _raw % 16
                _row = palmap.get(_bk)
                if _row is None:
                    continue
                _r = list(_row)
                _r[_bi] = _u16_rgba(_c)
                palmap[_bk] = _r
    items = []
    for _k, _c in enumerate(cids):
        if isinstance(_c, (tuple, list)):
            items.append((_c[0], _c[1], _c[2]))
        else:
            items.append((_c, _k, 0))
    _ncols = max(it[1] for it in items) + 1
    _nrows = max(it[2] for it in items) + 1
    out = Image.new('RGBA', (240 * _ncols, 160 * _nrows), (0, 0, 0, 0))
    opx = out.load()
    for _cid, _col, _row in items:
        co0 = ca + _cid * 300
        if co0 + 300 > rom.n:
            continue
        for mi in range(150):
            mid = rom.u16(co0 + mi * 2)
            if mid >= nmeta:
                continue
            mo = ta + mid * 8
            mx, my = (mi % 15) * 16 + _col * 240, (mi // 15) * 16 + _row * 160
            for q in range(4):
                e = rom.u16(mo + q * 2)
                t = e & 0x3FF
                if t == 0:
                    continue
                hf = (e >> 10) & 1
                vf = (e >> 11) & 1
                bank = (e >> 12) & 0xF
                if t in vmap:
                    nib = fnib[vmap[t]]
                else:
                    ti = hi if t < 512 else lo
                    lt = t if t < 512 else t - 512
                    if ti >= len(ts) or ts[ti] is None or ts[ti].get('nib') is None:
                        continue
                    gg = ts[ti]
                    if lt >= gg['nib'].shape[0]:
                        continue
                    nib = gg['nib'][lt]
                pal = palmap.get(bank)
                if pal is None:
                    continue
                gx, gy = mx + (q % 2) * 8, my + (q // 2) * 8
                for y in range(8):
                    for x in range(8):
                        v = int(nib[7 - y if vf else y][7 - x if hf else x])
                        if v == 0 or v >= len(pal):
                            continue
                        c = pal[v]
                        opx[gx + x, gy + y] = (c[0], c[1], c[2], 255)
    return out


def _anim_rows_image(tiles, bpp, pal, rows):
    """按「每行图块数」列表把图块排成图（左对齐，宽 = max(rows)）：
    用于行宽不等的动画图块表（如 ANIM_EFACILITY124 = [3,3,4,4,4]）。"""
    stride = 64 if bpp == 8 else 32
    nt = len(tiles) // stride
    if not rows:
        return None
    W = max(rows) * 8
    H = len(rows) * 8
    img = Image.new('RGBA', (W, H), (0, 0, 0, 0))
    px = img.load()
    t = 0
    for r, w in enumerate(rows):
        for c in range(w):
            if t >= nt:
                break
            o = t * stride
            for yy in range(8):
                for xx in range(8):
                    if bpp == 8:
                        v = tiles[o + yy * 8 + xx]
                    else:
                        byte = tiles[o + yy * 4 + xx // 2]
                        v = (byte & 0x0F) if xx % 2 == 0 else (byte >> 4)
                    if v and v < len(pal):
                        px[c * 8 + xx, r * 8 + yy] = pal[v]
            t += 1
    return img


def _anim_interleave_image(tiles, bpp, pal, cols):
    """后一半图块交替插到前一半的下一行（= 行序 [0..cols-1], [half..half+cols-1], [cols..], …）"""
    stride = 64 if bpp == 8 else 32
    nt = len(tiles) // stride
    half = nt // 2
    order = []
    for k in range(0, half, cols):
        order.extend(range(k, min(k + cols, half)))
        order.extend(range(half + k, min(half + k + cols, nt)))
    W = cols * 8
    H = ((len(order) + cols - 1) // cols) * 8
    img = Image.new('RGBA', (W, H), (0, 0, 0, 0))
    px = img.load()
    for i, t in enumerate(order):
        if t >= nt:
            break
        o = t * stride
        cx, cy = (i % cols) * 8, (i // cols) * 8
        for yy in range(8):
            for xx in range(8):
                if bpp == 8:
                    v = tiles[o + yy * 8 + xx]
                else:
                    byte = tiles[o + yy * 4 + xx // 2]
                    v = (byte & 0x0F) if xx % 2 == 0 else (byte >> 4)
                if v and v < len(pal):
                    px[cx + xx, cy + yy] = pal[v]
    return img


def _anim_grid_image(tiles, bpp, pal, grid):
    """按显式网格拼图：grid[行][列] = None 或 (源图块号, hflip[, vflip])。"""
    stride = 64 if bpp == 8 else 32
    nt = len(tiles) // stride
    W = max(len(r) for r in grid)
    H = len(grid)
    img = Image.new('RGBA', (W * 8, H * 8), (0, 0, 0, 0))
    px = img.load()
    for ry, row in enumerate(grid):
        for cx, cell in enumerate(row):
            if not cell:
                continue
            t = cell[0]
            hf = cell[1] if len(cell) > 1 else 0
            vf = cell[2] if len(cell) > 2 else 0
            if t < 0 or t >= nt:
                continue
            o = t * stride
            for yy in range(8):
                for xx in range(8):
                    if bpp == 8:
                        v = tiles[o + yy * 8 + xx]
                    else:
                        b = tiles[o + yy * 4 + xx // 2]
                        v = (b & 0x0F) if xx % 2 == 0 else (b >> 4)
                    if v and v < len(pal):
                        px[cx * 8 + (7 - xx if hf else xx),
                           ry * 8 + (7 - yy if vf else yy)] = pal[v]
    return img


def _compose_bgmap_raw(rom, map_index, g, pal):
    """用指定的图块集（g: _stage_gfx 结果，含 tiles）和 16 色调色板 pal 拼一张 gBgMapOffsets 地图。"""
    e = BG_MAP_TABLE + map_index * 4
    if e + 4 > rom.n or not g or not pal:
        return None
    t = e + rom.u32(e)
    if not (0 <= t < rom.n - 8) or rom.u32(t) != 0x00010001:
        return None
    w, h = rom.u16(t + 4), rom.u16(t + 6)
    if not (1 <= w <= 64 and 1 <= h <= 64):
        return None
    d = t + 8
    nt = len(g['tiles']) // 32
    img = Image.new('RGBA', (w * 8, h * 8), (0, 0, 0, 0))
    px = img.load()
    for i in range(w * h):
        ent = rom.u16(d + i * 2)
        tile = ent & 0x3FF
        hf = (ent >> 10) & 1
        vf = (ent >> 11) & 1
        if tile >= nt:
            continue
        o = tile * 32
        tx, ty = (i % w) * 8, (i // w) * 8
        for yy in range(8):
            for xx in range(8):
                b = g['tiles'][o + yy * 4 + xx // 2]
                v = (b & 0xF) if xx % 2 == 0 else (b >> 4)
                if not v:
                    continue
                c = pal[v]
                px[tx + (7 - xx if hf else xx), ty + (7 - yy if vf else yy)] = (c[0], c[1], c[2], 255)
    return img


# 图块动画（gTilesetAnims）输出文件夹名：ANIM_* 是反编译里的表名，这里按所属关卡重命名（与 stage_anim 里其它动画同一风格）
TILESET_ANIM_OUTNAME = {
    'ANIM_LAVA0': 'volcano_lava_surface',
    'ANIM_SPIKE_SCREW': 'volcano_spike_screw',
    'ANIM_LAVA_GLASS': 'volcano_lava_glass',
    'ANIM_VOLCANO_14': 'volcano_tile14',
    'ANIM_ERUPTION': 'volcano_eruption_tiles',
    'ANIM_LAVA_RIVER': 'volcano_lava_river_tiles',
    'ANIM_REPAIR_FACTORY_CONVEYOR': 'repair_factory_conveyor',
    'ANIM_IRON_SCRAP': 'repair_factory_iron_scrap',
    'ANIM_FACTORY92': 'repair_factory_tile92',
    'ANIM_MUSHROOM1': 'old_residential_mushroom1',
    'ANIM_MUSHROOM2': 'old_residential_mushroom2',
    'ANIM_MUSHROOM3': 'old_residential_mushroom3',
    'ANIM_WOOD56': 'old_residential_wood56',
    'ANIM_CMD_TELEPORTER_EMISSION': 'resistance_base_teleporter_emission',
    'ANIM_ICE_BASE_PIPELINE': 'ice_base_pipeline',
    'ANIM_ELEC_LEAKAGE': 'sunken_library_elec_leakage',
    'ANIM_ELECARC': 'sunken_library_elecarc',
    'ANIM_ELECCAGE': 'sunken_library_eleccage',
    'ANIM_PROLOGUE_SNOW': 'prologue_snow',
    'ANIM_UNK93': 'energy_facility_tile93',
    'ANIM_EFACILITY_CRYSTAL': 'energy_facility_crystal',
    'ANIM_UNK101': 'energy_facility_tile101',
    'ANIM_FAN': 'energy_facility_fan',
    'ANIM_ELEC_METER': 'energy_facility_elec_meter',
    'ANIM_EFACILITY_LIQUID': 'energy_facility_liquid',
    'ANIM_EFACILITY124': 'energy_facility_reactor124',
    'ANIM_MISSILE_CONVEYOR': 'missile_factory_conveyor',
    'ANIM_MISSILE_CONSOLE': 'missile_factory_console',
    'ANIM_BEACON_LIGHT': 'missile_factory_beacon_light',
    'ANIM_BUILDING_SMOKE': 'missile_factory_building_smoke',
    'ANIM_GELEVATOR_PF': 'giant_elevator_platform',
    'ANIM_ANATRE_SPHERE': 'anatre_forest_sphere',
    'ANIM_OCEAN_AQUARIUM': 'ocean_aquarium',
    'ANIM_PROPELLER_PUMP': 'ocean_propeller_pump',
    'ANIM_ELECCAGE2': 'weil_labo_eleccage',
}


def export_stage_anims(rom, out_dir, log=print):
    """舞台图块动画（gTilesetAnims）逐帧渲染 + 火山喷发 8 帧。

    LOAD_ANIM_TILES 只 RequestGraphicTransfer（图形）到 gTilesetAnims[i].g.tileId，
    LoadPalette 里 pal.size=0（不改调色板）——所以动画帧的颜色来自当时载入的 tileset 调色板，
    调色板 bank 由图块项的高 4 位决定。这里按 chunk map 里引用这些图块项的统计，
    取使用最多的 (tileset 下标, bank) 来上色。
    """
    os.makedirs(out_dir, exist_ok=True)
    made = 0
    usage_cache = {}
    for name, start, cnt, stage in TILESET_ANIMS:
        adir = os.path.join(out_dir, TILESET_ANIM_OUTNAME.get(name, name))
        os.makedirs(adir, exist_ok=True)
        for i in range(cnt):
            p = TILESET_ANIM_TABLE + (start + i) * 20
            g = rom._gfx_entry(p)
            if g is None:
                continue
            nt = len(g['tiles']) // 32
            comp = ANIM_COMPOSE.get(name)
            if comp is not None:
                # 这类动画不是独立小图：图块是盖在关卡 chunk 上的整屏背景，要按 chunk 位置合成。
                # 动画图块按 map2d 规则映射：map2d=1 时 VRAM 里按行 stride 32 摆（tile 号非连续）
                _props = rom.u16(p + 10)
                _rowsz = g.get('row', 0) or 0
                _vmap = {}
                if _props & 1:
                    _tpr = max(1, _rowsz // 32)
                    for _i in range(nt):
                        _r, _c2 = divmod(_i, _tpr)
                        _vmap[g['tile'] + _r * 32 + _c2] = _i
                else:
                    for _i in range(nt):
                        _vmap[g['tile'] + _i] = _i
                _palov = None
                if ANIM_OBJECT_PALS.get(name):
                    _palov = []
                    for _pid in ANIM_OBJECT_PALS[name]:
                        _pp = panim_load(rom, _pid)
                        if not _pp or not _pp.get('colors'):
                            continue
                        _nf = len(_pp['colors'])
                        _pf = i if _nf == cnt else min(_nf - 1, (i * _nf) // cnt)
                        _palov.append((_pp, _pf))
                img = _stage_anim_composed(rom, comp[0], comp[1], comp[2], _nibble_tiles(g), _vmap, pal_ov=_palov)
                if img is not None:
                    if len(comp) > 3 and comp[3]:
                        img = img.crop(comp[3])
                    nx = ANIM_COMPOSE_EXT_ROWS.get(name)
                    if nx:
                        extra = img.crop((0, 0, img.width, 8)).transpose(Image.ROTATE_180)
                        big = Image.new('RGBA', (img.width, img.height + 8 * nx), (0, 0, 0, 0))
                        big.paste(img, (0, 0))
                        for k in range(nx):
                            big.paste(extra, (0, img.height + 8 * k))
                        img = big
                    img.save(os.path.join(adir, 'frame_%02d.png' % i))
                    made += 1
                continue
            ov = TILESET_ANIM_PAL.get(name)
            if ov is not None:
                ts_idx, bank = ov
            else:
                want_ts = TILESET_ANIM_TS.get(name)
                key = (stage, g['tile'], nt, want_ts)
                if key not in usage_cache:
                    usage_cache[key] = _anim_usage(rom, stage, g['tile'], nt, want_ts)
                ts_idx, bank = usage_cache[key]
            pal = None
            if ts_idx is not None:
                addrs = dict(STAGE_TILESET_ADDRS).get(stage) or []
                if ts_idx < len(addrs):
                    gg = _stage_gfx(rom, addrs[ts_idx])
                    if gg and gg['pal']:
                        dst = gg.get('dst', 0)
                        off = (bank - dst) * 16
                        if 0 <= off and off + 16 <= len(gg['pal']):
                            pal = gg['pal'][off:off + 16]
                        else:
                            pal = gg['pal'][:16]
            if not pal:
                # 退回旧逻辑：找装得下这段图块的 tileset + bg map 里用的 bank
                pal, dst = _stage_anim_pal(rom, stage, g['tile'], nt, TILESET_ANIM_TS.get(name))
                if not pal:
                    continue
                b2 = _stage_anim_bank(rom, stage, g['tile'], nt)
                if b2 is not None and b2 >= dst:
                    off = (b2 - dst) * 16
                    pal = pal[off:off + 16] if off + 16 <= len(pal) else pal[:16]
                else:
                    pal = pal[:16]
            _folds = ANIM_OBJECT_PALS.get(name)
            if _folds and pal:
                _pl = list(pal)
                for _pid in _folds:
                    _pp = panim_load(rom, _pid)
                    if not _pp or not _pp.get('colors'):
                        continue
                    _nf = len(_pp['colors'])
                    _pf = i if _nf == cnt else min(_nf - 1, (i * _nf) // cnt)
                    for _k, _c in enumerate(_pp['colors'][_pf]):
                        _raw = _pp['start_raw'] + _k
                        if _raw // 16 == bank:
                            _pl[_raw % 16] = _u16_rgba(_c)
                pal = _pl
            # props bit0 = map2d：行是按「字节」给的（32 字节 = 1 个图块），每行 rowsize/32 个图块，
            # 在 VRAM 里放到 32 格宽的行的前几格（与 map 的宽度一致）；非 map2d 才是线性顺序的条。
            props = rom.u16(p + 10)
            rowsz = g.get('row', 0) or 0
            if props & 1:
                tpr = max(1, rowsz // 32)
                if tpr >= nt and nt % 2 == 0:
                    # 单行 graphic（rowsize == size，整张图在 VRAM 里是一条）：这批动画在场景里是分成
                    # 上下两行摆的（按单行排成长条是错的排列）。
                    # 例：ANIM_ANATRE_SPHERE 4 图块 → 2×2（16×16 的眼睛），
                    #     ANIM_BEACON_LIGHT 12 图块 → 6×2（48×16 的回転灯）。
                    tpr = nt // 2
                rowpx = tpr * 8
            else:
                # map2d=0 的 rowsize 也是「字节」：32B = 1 图块。能整除就按行宽 = rowsz/32 图块排
                # （EFACILITY_CRYSTAL 64B→2 列×4 行 = 16×32、FAN 256B→8×4、LAVA_GLASS 96B→3×4 …）；
                # 除不尽（如 144B/80B）才当像素整条。
                if rowsz and rowsz % 32 == 0:
                    tpr = rowsz // 32
                    rowpx = tpr * 8
                else:
                    rowpx = rowsz
            if name in ANIM_HALF_INTERLEAVE:
                img = _anim_interleave_image(g['tiles'], g['bpp'], pal, ANIM_LAYOUT.get(name, 4))
                rowpx = None
            elif name in ANIM_LAYOUT:
                lay = ANIM_LAYOUT[name]
                if isinstance(lay, (list, tuple)):
                    img = _anim_rows_image(g['tiles'], g['bpp'], pal, lay)
                    rowpx = None
                else:
                    rowpx = lay * 8
            if rowpx is not None:
                img = tiles_preview(g['tiles'], g['bpp'], pal, rowpx)
            if name in ANIM_GRID:
                img = _anim_grid_image(g['tiles'], g['bpp'], pal, ANIM_GRID[name])
            if img is None:
                continue
            if name in ANIM_HALF_ROT:
                half = img.transpose(Image.ROTATE_180) if ANIM_HALF_ROT[name] == 180 else img.transpose(Image.FLIP_TOP_BOTTOM)
                full = Image.new('RGBA', (img.width, img.height * 2), (0, 0, 0, 0))
                full.paste(img, (0, 0))
                full.paste(half, (0, img.height))
                img = full
            img.save(os.path.join(adir, 'frame_%02d.png' % i))
            made += 1
    # 火山喷发 8 帧（Volcano_Layer6Update/Draw）：
    #   BGCNT = PRIORITY(3) | CHARBASE(1) | MOSAIC | TXT256x512；Bg_LoadMap(..., BG_VOLCANO_47 + unk_10/6, 7, 2 + ((unk_10&1)<<5))
    #   pair = 0x64 → tileset0 = volcano[6]（tileId 0 → charbase1 偏移 0），tileset1 = volcano[4]（tileId 512 → 偏移 512）。
    #   bgmap 47..54 的 tile 号全 < 512 且最大 445（volcano[6] 刚好 448 个）→ 图块用 volcano[6]；
    #   bank nibble 全是 4 → 调色板取 volcano[6] 的 bank4（dst2，3 个 bank: 2..4）。
    vdir = os.path.join(out_dir, 'volcano_eruption')
    os.makedirs(vdir, exist_ok=True)
    va = dict(STAGE_TILESET_ADDRS).get('volcano') or []
    vg = [_stage_gfx(rom, a) for a in va]
    v_tiles = vg[6] if len(vg) > 6 else None
    vpal = None
    if len(vg) > 6 and vg[6] and vg[6].get('pal'):
        off = (4 - vg[6].get('dst', 0)) * 16
        if 0 <= off and off + 16 <= len(vg[6]['pal']):
            vpal = vg[6]['pal'][off:off + 16]
    for i in range(8):
        img = _compose_bgmap_raw(rom, 47 + i, v_tiles, vpal)
        if img is None:
            continue
        img.save(os.path.join(vdir, 'frame_%02d.png' % i))
        made += 1
    log('  stage anims: %d' % made)
    return made


# 半透明层（map_def.c 的 BLDCNT/BLDALPHA 混合，eva/16 为 TGT1 图层的透明度）：
#   ocean     BG_OCEAN_45/46（Ocean_Layer2Update 里同时加载 45/46）：BLDALPHA_BLEND(4, 12)
#   sunken    BG_SUNKEN_LIBRARY_67/68（Layer2Update 里同时加载 67/68）：(4, 12)
#             BG_SUNKEN_LIBRARY_69/70（Layer3Update 加载 69/70，默认 (4, 12)，放电时偶发 (10, 12)）
#   missile   BG_MISSILE_FACTORY_81/82（Layer4Update 加载，Layer4Draw 用 TGT1_BG2）：(8, 12)
# 注：ice_base / weil_labo / area_x2 / twilight_desert / spacecraft / resistance_base / energy_facility 等
#     的半透明层是 chunk 实时拼的（或渐变动画），对应的不是我们导出的 gBgMapOffsets 地图，不设静态 alpha。
STAGE_BG_ALPHA = {
    45: 4 / 16, 46: 4 / 16,
    67: 4 / 16, 68: 4 / 16, 69: 4 / 16, 70: 4 / 16,
    81: 8 / 16, 82: 8 / 16,
}


# 关卡全图（地形层，chunk 拼接）：数据来自 gStageTileDatas（0x0863C578，18 项 x 3 个相对指针：
#   metatile / attrs / chunks，都相对本项首地址）+ 各 stage 的 ChunkMap1（[stride, nullID, w, h] +
#   stride*h 个 chunk id，行之间可能有 pad：stride 可以 > w，如冰基地 64/48）
#   与 tilesetOffset（[strideShift, mask, w, h] + 每个 chunk 1 字节 = tileset[0]<<4 | tileset[1]）。
#   每 chunk = 15x10 个 metatile（16x16px）= 240x160px；每个 metatile = 2x2 个 GBA tile 项。
#   游戏内（world.c）：
#     * UpdateStageTileset 只在 chunk 坐标落在 tilesetOffset 的 w×h 内时更新图块集，表外沿用上一个
#       （静态图按同列向上一行近似；ocean 11 行表只有 8 行、old_residential 18 行表只有 10 行等）。
#     * nullID 的 chunk 不是空：LoadTerrainLayerAllChunks 用 chunks[nullID][0] 这一个 metatile 铺满整块。
#     * 两个 tileset 同时载入：tile<512 用 tileset[0]（高 4 位），tile>=512 用 tileset[1]（低 4 位）。
#     * stage0 (ST_NONE) 的 gStageTileDatas[0] 只有 4 个 metatile / 1 个 chunk，是占位数据，不导出。
# 逻辑宽度 > 地形 chunk map 宽度的 stage（右半复用同一张 tilemap，tilesetOffset 用 +W0 的列）：
#   snowy_plains: 地形 ChunkMap1 32 宽（480 tile），但 stage 实际 64 chunk（15360 px = MAX_X），
#   脚本坐标到 13696/15360，tilesetOffset 表 64 列（cols 32..50=06、51..53=07、54..56=87、57..63=06）。
# 逻辑宽度是地形 chunk map 两倍、两半各用一套 tilesetOffset 的 stage → 分成两张图分别输出：
#   snowy_plains: 前半 (逻辑 x 0..7680, pair cols 0..31 = 0x05/0x06)、后半 (x 7680..15360, pair cols 32..63 = 0x06/0x07/0x87)
STAGE_SPLIT = {'snowy_plains': 2}
STAGE_WRAP_X = {}
# 这些 stage 用 strict_fit：chunk 的 bank 超出该格 pair 调色板覆盖 → 整块不画（snowy_plains 的 boss 房数据在左半 pair 0x06 下覆盖不到）
STAGE_STRICT_FIT = {'snowy_plains'}
# 这些 stage 的视差层（bgFns 改 scrollRate/scrollOffset，但 DRAW 仍是 MapLayer_DrawGeneral）
# 按 chunk 坐标画进关卡全图（不还原视差位移）：
#   missile_factory  背景层 bgFns 2/3/10 就是厂房里的橙色格栅背景、导弹本体和屋顶，不画会露底
STAGE_PARA_DRAW = set()
# 这些 stage 的地形层不能用「chunk 逐块渲染」：游戏里 Init 的 ShiftTiles 复制的是 metatile id（tilemap 层），
# 同一批 chunk id 落到目标位置后要用目标 chunk 的 tileset pair 上色（直接贴渲染后的像素会把 pair 搞错）。
# 改为：先铺 metatile tilemap → 做 Shift → 再按 metatile 所在 chunk 的 pair 渲染；其它层（视差/特效 chunkmap）不画进全图。
STAGE_TILEMAP_RENDER = {'missile_factory'}
# 这些 stage 不拼成一张图：地形层（layer0）出 stage_maps/<NN>_<stage>.png，
# layer1/layer2 的 chunkmap 当静态前景/背景出 stage_bg/<stage>_L1.png / _L2.png（bbox 裁好，同其他 stage 的 _L1/_L2）：
#   missile_factory：layer1/layer2 在游戏里是视差层（Layer2/3/4/5/7/10 各自改 scroll / 栅格），
#   与地形 1:1 拼在一起会错位（如右上残骸房 7D/7E 的背景和 4E/4F 前景），所以分开出。
STAGE_SPLIT_LAYERS = {'missile_factory'}
# 被 ShiftTiles 当「模板」存的区块：这些 chunk 的 id 本来是给目标位置的 tileset 画的（Init 会把它们复制下去，
# 原地永远不会被镜头看到），按原地 tilesetOffset pair 渲染会得到别的 tileset 的乱码图块。
# 指定 (x0, y0, x1, y1, pair) 按目标位置的 pair 上色 → 和底部大厅一样的正常画面。
#   missile_factory：
#     行 1..3 × 列 17..25（0x51..0x53 / 0x61..0x63 / 0x47..0x4D）= Init 的 ShiftTiles(255,100,{255,20,135,20}) 模板
#     行 5..7 × 列 17..25（0x27..0x28 / 0x37..0x38 / 0x47..0x48 等）= 掉落事件的 ShiftTiles(255,90,{255,50,135,30}) 模板
#   两块都是底部大厅（行 9..11）的模板，底部大厅用 pair 0x34（tileset0=ts3, tileset1=ts4）→ 按 0x34 上色。
STAGE_TILEMAP_PAIR_FIX = {
    'missile_factory': [(17, 1, 25, 4, 0x34), (17, 5, 26, 8, 0x34)],
}
# layer1/layer2 的 chunkmap 某些格在原 tilesetOffset 下 pair 不对（游戏里 layer 的 tileset 是跟着相机 chunk 走的）：
#   missile_factory layer1 列 9..16 行 1..9 的 nibble-0 斜向火箭带 → 用 pair 0x21（tileset0=ts2 导弹专用 tileset，tileset1=ts1）
STAGE_LAYER_PAIR_FIX = {
    'missile_factory': {1: [(9, 1, 17, 10, 0x21)]},
}


# 裁掉游戏里用不到的区域（单位 chunk；最终画布 = (x0, y0, x1, y1) 这块）：
#   ocean       rows 8..10 是 rows 3..5 的副本带（Ocean_BreakBlock 用 ShiftTiles 从 y+800 复制过来的
#               “崩掉后”变体），脚本坐标 y<=928 → 玩家不会去，只保留 rows 0..7
#   spacecraft  cols 18..24 的两座塔：脚本坐标最大 x≈4184（col 17），这两座塔从不进入，只保留 cols 0..17
STAGE_TRIM = {
    'ocean': (0, 0, 50, 8),
    'spacecraft': (0, 0, 18, 13),
}


# Init 时用 ShiftTiles 重排 tilemap 的 stage（dst_x, dst_y, src_x, src_y, w, h，单位 tile=16px）：
#   missile_factory  MissileFactory_Init: ShiftTiles(0xFF,100,{255,20,135,20})
#   snowy_plains     SnowyPlains_Init:   ShiftTiles(0,81,{0,80,240,69}); ShiftTiles(240,111,{240,110,150,49})
STAGE_INIT_SHIFTS = {
    'missile_factory': [(255, 100, 255, 20, 135, 20)],
    'snowy_plains': [(0, 81, 0, 80, 240, 69), (240, 111, 240, 110, 150, 49)],
}

# snowy_plains 的 ChunkMap1（32×16）里地形是两条互不相连的斜线轨迹：
#   上半条 = 左半关（世界 x 0..7680），下半条 = 右半关（世界 x 7680..15360）。
# 引擎的 tilemap 只有 480 宽（32 chunk），两条轨迹都装在同一张 480×160 的 tilemap 里，右半靠 +1 行 wrap 读。
# 所以导出时：左半只保留上半条（+ chunk id 0x00 格），右半只保留下半条（同一条轨迹的格子）。
STAGE_TRACK_SPLIT = {'snowy_plains'}
# 层内按 nibble 分优先度（bgFns 的 UPDATE 里会改 BGCNT_PRIORITY）：
#   snowy_plains layer1：nibble 2（SnowyPlains_Layer2Update）/ 7（Layer7Update）把优先度改成 3（在地形后面）
#   （mapDef 的 prio 里 layer1 = 1 = 最前）；nibble 1 仍用 prio 1。
STAGE_LAYER_PRIO_SPLIT = {'snowy_plains': {1: {1: 1, 2: 3, 7: 3}}}
# 合成后按内容 bbox 裁掉四周空白（snowy_plains 裁完 13680×2288 = 左半 x 240.. 右半到 13919）
STAGE_BBOX_CROP = {'snowy_plains'}


STAGE_MAP_TABLE = 0x63C578
STAGE_MAPS = [
    # (name, tileset_key, (ChunkMap1, ChunkMap2, ChunkMap3), tilesetOffset_addr, (prio0, prio1, prio2),
    #  chunkBehavior_addr, 画 chunk map 的 bgFns 下标集合, 视差（改 scrollRate/scrollOffset）的 bgFns 下标集合)
    # 三个 ChunkMap 对应 MapDef.maps[0..2]：terrain / layer1(BG2) / layer2(BG3)，按 ROM 顺序排列。
    # 集合 = 该 stage 的 sXxxLayerRoutine 里 [LAYER_DRAW] 为 MapLayer_DrawGeneral（或内部调用它）的下标；
    # 其它（NULL=层关闭、或走 bg map 的特殊绘制）的格子在游戏里不画该层的 chunk map。
    ('stage0', 'snow', (0x833A358, 0x833A3EC, 0x833A480), 0x833A514, (2, 1, 3), 0x833A5A8, {1}, set()),
    ('spacecraft', 'snow', (0x833A7A8, 0x833A94C, 0x833AAF0), 0x833AC94, (3, 1, 3), 0x833AE38, {1, 5}, set()),
    ('volcano', 'volcano', (0x833B284, 0x833B488, 0x833B68C), 0x833B890, (2, 1, 2), 0x833BA94, {1, 2, 3, 4, 5, 7, 8}, {2, 3, 4, 5}),
    ('ocean', 'waterside', (0x833C004, 0x833C2C8, 0x833C4CC), 0x833C6D0, (2, 0, 3), 0x833C8D4, {1, 5, 6}, {5}),
    ('repair_factory', 'factory', (0x833CDF4, 0x833CF38, 0x833D07C), 0x833D1C0, (2, 1, 3), 0x833D304, {1, 2, 3}, {2, 3}),
    ('old_residential', 'ruin', (0x833D694, 0x833D8D8, 0x833DA1C), 0x833DB60, (2, 2, 1), 0x833DCA4, {1, 3, 4, 5, 7, 8, 9}, {3, 4, 5, 8}),
    ('missile_factory', 'missile', (0x833E1CC, 0x833E390, 0x833E554), 0x833E718, (2, 2, 3), 0x833E8DC, {1, 2, 3, 5, 6, 9, 10}, {2, 3, 10}),
    ('twilight_desert', 'desert', (0x833EE94, 0x833F018, 0x833F19C), 0x833F320, (2, 1, 3), 0x833F4A4, {1, 3, 5}, {5}),
    ('anatre_forest', 'forest', (0x833F890, 0x833FA54, 0x833FB98), 0x833FCDC, (3, 3, 3), 0x833FE20, {1, 2, 3, 5}, {2, 3}),
    ('ice_base', 'antarctic', (0x83402F4, 0x83404F8, 0x83406FC), 0x8340900, (2, 3, 3), 0x8340B04, {1, 2, 4, 5}, {4, 5}),
    ('area_x2', 'area_x2', (0x8340FF0, 0x8341234, 0x8341478), 0x83416BC, (2, 3, 3), 0x8341900, {1, 2, 4, 5, 6}, {5, 6}),
    ('energy_facility', 'plant', (0x8341E6C, 0x8341FF0, 0x8342174), 0x83422F8, (2, 1, 1), 0x834247C, {1, 2, 5, 6}, {2}),
    ('snowy_plains', 'snow', (0x83428B8, 0x8342ABC, 0x8342EC0), 0x83432C4, (2, 1, 3), 0x83436C8, {1, 2, 3, 7}, {3}),
    ('sunken_library', 'waterside', (0x8343FC8, 0x83440EC, 0x8344210), 0x8344334, (2, 0, 3), 0x8344458, {1, 5}, set()),
    ('giant_elevator', 'elevator', (0x834479C, 0x8344A60, 0x8344D24), 0x8344FE8, (2, 3, 3), 0x83452AC, {1, 2, 6}, {2, 6}),
    ('sub_arcadia', 'sub_arcadia', (0x8345904, 0x8345BC8, 0x8345E8C), 0x8346150, (2, 2, 3), 0x8346414, {1, 2, 3}, {2, 3}),
    ('weil_labo', 'weil_labo', (0x8346AB0, 0x8346C14, 0x8346D58), 0x8346E9C, (3, 3, 3), 0x8346FE0, {1, 2, 3, 4, 5, 6, 7, 9, 10}, {2, 3, 4, 6}),
    ('resistance_base', 'resistance_base', (0x834737C, 0x8347460, 0x8347544), 0x8347628, (3, 2, 3), 0x834770C, {1, 2, 3, 4, 5, 6, 7, 9, 10}, {4, 5}),
]


_NIB_MEMO = {}


def _nibble_tiles(g):
    """图块集 → (ntiles, 8, 8) 的 4bpp 像素索引数组（低 4 位 = 左像素，高 4 位 = 右像素）。"""
    t = g['tiles']
    v = _NIB_MEMO.get(t)
    if v is not None:
        return v
    n = len(t) // 32
    b = np.frombuffer(t[:n * 32], dtype=np.uint8).reshape(n, 8, 4)
    out = np.empty((n, 8, 8), dtype=np.uint8)
    out[:, :, 0::2] = b & 0xF
    out[:, :, 1::2] = b >> 4
    if n:
        _NIB_MEMO[t] = out
    return out


_META_IDX_CACHE = {}
_META_IDX_KEEP = {}


def _meta_index_block(rom, tiles_addr, nmeta, A, B, pair, mid):
    """metatile → (调色板索引块 uint8[16,16]（0 = 透明，其余 = bank*16 + 色号）, 遮罩 bool[16,16])。
    索引块只跟 metatile id / pair 的图块集有关、与调色板无关 → 全局缓存，跨帧/跨次渲染复用；
    换了调色板只要 full[idx] 一次 gather 就能重新上色。"""
    an = A['nib'] if (A and A.get('nib') is not None) else None
    bn = B['nib'] if (B and B.get('nib') is not None) else None
    # 用 nib 数组身份做键（图块集被 patch 换过 nib 时自动区分；_META_IDX_KEEP 持有引用防止 id 复用）
    if an is not None:
        _META_IDX_KEEP[id(an)] = an
    if bn is not None:
        _META_IDX_KEEP[id(bn)] = bn
    ck = (id(an), id(bn), mid)
    v = _META_IDX_CACHE.get(ck)
    if v is not None:
        return v
    res = (None, None)
    mo = tiles_addr + mid * 8
    if 0 <= mid < nmeta and mo + 8 <= rom.n:
        idx = np.zeros((16, 16), dtype=np.uint8)
        for k in range(4):
            e = rom.u16(mo + k * 2)
            tile = e & 0x3FF
            hf = (e >> 10) & 1
            vf = (e >> 11) & 1
            bank = ((e >> 12) & 0xF) * 16
            g = A if tile < 512 else B
            lt = tile if tile < 512 else tile - 512
            if g is None or g.get('nib') is None or lt >= g['nib'].shape[0]:
                continue
            nib = g['nib'][lt]
            if hf:
                nib = nib[:, ::-1]
            if vf:
                nib = nib[::-1, :]
            sub = idx[k // 2 * 8:k // 2 * 8 + 8, (k % 2) * 8:(k % 2) * 8 + 8]
            np.copyto(sub, (nib.astype(np.uint16) + bank).astype(np.uint8), where=(nib != 0))
        res = (idx, idx != 0)
    _META_IDX_CACHE[ck] = res
    return res


def _stage_layer_image(rom, tiles_addr, chunks_addr, nmeta, gfx, to, tshift, tw, th,
                       cm, is_terrain, null_mid, meta_cache, pal_cache,
                       beh=None, layer_idx=0, draw_set=None, col_off=0, strict_fit=False,
                       pair_col_fn=None, pair_fix=None, clip=None):
    """渲染一层的 chunk map，返回 RGBA PIL Image（或 None）。

    beh = (addr, shift, bw, bh)：u16 头 [shift, mask, width, height] + 8 字节后是 w×h 个 u16。
    draw_set = 该 stage 里既画 chunk map、又是世界坐标 1:1（update 不改 scrollRate/scrollOffset）
    的 bgFns 下标集合；格子 nibble 不在集合里 → 跳过（层关闭 / 特殊绘制 / 视差层）。
    col_off = tilesetOffset 的列偏移（snowy_plains 右半复用同一张 chunk map 但 pair 取 cols 32..63）。
    strict_fit = True 时，若 chunk 里任一非 0 图块用了该格 pair 调色板覆盖不到的 bank，则整块不画。
    clip = (cx0, cy0, cx1, cy1)：只渲染这些 chunk 格（省内存/时间，返回的图就是该区域）。
    """
    cm -= 0x08000000
    if cm + 4 > rom.n:
        return None
    stride, null_id, w, h = rom.data[cm], rom.data[cm + 1], rom.data[cm + 2], rom.data[cm + 3]
    if not (1 <= w <= 128 and 1 <= h <= 64 and w <= stride <= 128):
        return None
    if cm + 4 + stride * h > rom.n:
        return None
    ids = rom.data[cm + 4: cm + 4 + stride * h]
    if not is_terrain and all(v == null_id for v in ids):
        return None
    ow = w
    vx0, vy0, vx1, vy1 = 0, 0, ow, h
    if clip:
        vx0 = max(0, min(clip[0], ow - 1))
        vy0 = max(0, min(clip[1], h - 1))
        vx1 = max(vx0 + 1, min(clip[2], ow))
        vy1 = max(vy0 + 1, min(clip[3], h))
    W, H = (vx1 - vx0) * 240, (vy1 - vy0) * 160
    canvas = np.zeros((H, W), dtype=np.uint32)
    bad_cache = {}
    data_ = rom.data
    _u16 = rom.u16
    _mid_cache = {}
    _gcols = {}

    def _gcols32(g):
        """tileset 调色板 → (dst*16, 可写入 bank 的色数, 整段 RGBA u32 数组)，同一 g 只算一次"""
        v = _gcols.get(id(g))
        if v is None:
            pal = np.array(g['pal'], dtype=np.uint32)
            b0 = g['dst'] * 16
            m = min(len(pal), 256 - b0)
            cols = pal[:, 0] | (pal[:, 1] << 8) | (pal[:, 2] << 16) | 0xFF000000
            v = (b0, m, cols)
            _gcols[id(g)] = v
        return v

    # 本 stage 所有 tileset 调色板能覆盖的 bank 集合（GBA 调色板加载只改写自己那段，别的 bank 保留之前载入的颜色）
    bank_mask = 0
    for _g in gfx:
        if _g and _g.get('pal'):
            _b0 = _g['dst'] * 16
            for _i in range(len(_g['pal'])):
                _j = _b0 + _i
                if 0 <= _j < 256:
                    bank_mask |= 1 << (_j // 16)
    beh_ok = False
    if beh is not None and draw_set:
        baddr, bshift, bw, bh = beh
        beh_ok = 1 <= bw <= 128 and 1 <= bh <= 64
    for cy in range(vy0, vy1):
        tcy = cy if cy < th else th - 1
        for cx in range(vx0, vx1):
            sc = cx
            sx = cx
            cid = ids[cy * stride + sx]
            if beh_ok and not is_terrain:
                by = cy if cy < bh else bh - 1
                bx = cx if cx < bw else bw - 1
                bo = baddr + 8 + ((by << bshift) + bx) * 2
                if bo + 2 <= rom.n:
                    nib = (_u16(bo) >> ((2 - layer_idx) * 4)) & 0xF
                    if nib not in draw_set:
                        continue
            tcx = cx + col_off + (pair_col_fn(cx, cy) if pair_col_fn else 0)
            if tcx >= tw:
                tcx = tw - 1
            ti = to + 4 + (tcy << tshift) + tcx
            if ti >= rom.n:
                continue
            pair = data_[ti]
            if pair_fix:
                for fx0, fy0, fx1, fy1, fp in pair_fix:
                    if fx0 <= cx < fx1 and fy0 <= cy < fy1:
                        pair = fp
                        break
            A = gfx[pair >> 4] if (pair >> 4) < len(gfx) else None
            B = gfx[pair & 0xF] if (pair & 0xF) < len(gfx) else None
            if A is None and B is None:
                continue
            if strict_fit and not (is_terrain and cid == null_id):
                ck = (pair, cid)
                bad = bad_cache.get(ck)
                if bad is None:
                    bad = False
                    co0 = chunks_addr + cid * 300
                    if co0 + 300 > rom.n:
                        bad = True
                    else:
                        for mi0 in range(150):
                            mid0 = _u16(co0 + mi0 * 2)
                            if mid0 >= nmeta:
                                continue
                            mo0 = tiles_addr + mid0 * 8
                            if mo0 + 8 > rom.n:
                                continue
                            for k0 in range(4):
                                e0 = _u16(mo0 + k0 * 2)
                                tv0 = e0 & 0x3FF
                                if tv0 == 0:
                                    continue
                                g0 = A if tv0 < 512 else B
                                lt0 = tv0 if tv0 < 512 else tv0 - 512
                                if g0 is None or g0.get('nib') is None or lt0 >= g0['nib'].shape[0]:
                                    bad = True
                                    break
                                b0 = (e0 >> 12) & 0xF
                                if not ((bank_mask >> b0) & 1):
                                    bad = True
                                    break
                            if bad:
                                break
                    bad_cache[ck] = bad
                if bad:
                    continue
            pkey = (pair, cx, cy)
            full = pal_cache.get(pkey)
            if full is None:
                full = np.zeros(256, dtype=np.uint32)
                filled = np.zeros(256, dtype=bool)
                # 先按当前 pair 的 A / B 两个 tileset 填（B 后写覆盖 A，等价先载 A 后载 B）
                for g in (A, B):
                    if not g or not g['pal']:
                        continue
                    b0, m, cols = _gcols32(g)
                    if m > 0:
                        full[b0:b0 + m] = cols[:m]
                        filled[b0:b0 + m] = True
                # pair 之外的 tileset 留下的 bank：metatile 的 palette bank 是全局的，
                # 当前 pair 没覆盖到的 bank 在游戏里会读到之前载过的同 stage tileset 的残留颜色
                # （例：missile_factory pair 0x01 的 chunk 0x46 用了 bank 8 → 只有 gfx3(dst 2, 7 banks) 能覆盖 bank 8）
                if not filled.all():
                    # 先看本行左侧最近的、调色板能覆盖该 bank 的 pair 用的是哪个 tileset
                    # （玩家从左往右推进，palette RAM 里残留的就是它；如 snowy_plains 列 24 的 bank 11
                    #  来自左边 pair 0x05 的 gfx5，而不是按 gfx 顺序取到的 gfx1）
                    order = []
                    for _b in range(16):
                        if filled[_b * 16:(_b + 1) * 16].any():
                            continue
                        for _xx in range(cx - 1, -1, -1):
                            _tx = _xx + col_off + (pair_col_fn(_xx, cy) if pair_col_fn else 0)
                            if _tx >= tw:
                                _tx = tw - 1
                            _p = data_[to + 4 + (tcy << tshift) + _tx]
                            _hit = None
                            for _gi in (_p >> 4, _p & 0xF):
                                _g = gfx[_gi] if _gi < len(gfx) else None
                                if _g and _g.get('pal'):
                                    _b0 = _g['dst'] * 16
                                    if _b0 <= _b * 16 < _b0 + len(_g['pal']):
                                        _hit = _gi
                                        break
                            if _hit is not None:
                                if _hit not in order:
                                    order.append(_hit)
                                break
                    order += [i for i in range(len(gfx)) if i not in order]
                    for _gi in order:
                        g = gfx[_gi]
                        if not g or not g['pal']:
                            continue
                        b0, m, cols = _gcols32(g)
                        if m <= 0:
                            continue
                        seg = slice(b0, b0 + m)
                        need = ~filled[seg]
                        if need.any():
                            sub = full[seg]
                            sub[need] = cols[need]
                            full[seg] = sub
                            filled[seg] = True
                pal_cache[pkey] = full
            is_null = is_terrain and cid == null_id
            if is_null:
                mids = None
            else:
                mids = _mid_cache.get(cid)
                if mids is None:
                    co = chunks_addr + cid * 300
                    if co + 300 > rom.n:
                        continue
                    mids = struct.unpack_from('<150H', data_, co)
                    _mid_cache[cid] = mids
            bx0, by0 = (cx - vx0) * 240, (cy - vy0) * 160
            for mi in range(150):
                mid = null_mid if is_null else mids[mi]
                if mid < 0 or mid >= nmeta:
                    continue
                key = (pair, mid)
                ent = meta_cache.get(key)
                if ent is None:
                    idx, imk = _meta_index_block(rom, tiles_addr, nmeta, A, B, pair, mid)
                    if idx is None:
                        meta_cache[key] = False
                        continue
                    ent = (full[idx], imk)
                    meta_cache[key] = ent
                if ent is False:
                    continue
                arr, msk = ent
                dst = canvas[by0 + (mi // 15) * 16: by0 + (mi // 15) * 16 + 16,
                             bx0 + (mi % 15) * 16: bx0 + (mi % 15) * 16 + 16]
                np.copyto(dst, arr, where=msk)
    rgba = np.empty((H, W, 4), dtype=np.uint8)
    rgba[..., 0] = canvas & 0xFF
    rgba[..., 1] = (canvas >> 8) & 0xFF
    rgba[..., 2] = (canvas >> 16) & 0xFF
    rgba[..., 3] = canvas >> 24
    return Image.fromarray(rgba, 'RGBA')


def _stage_track_zero_rects(rom, cm, part):
    """snowy_plains：ChunkMap1 的地形单元格分成两条互不相连的轨迹（非 null、非 0 的 chunk 按 4 邻接连通分量）。
    part 0（左半）：清掉“非上半条”和 null 格（只留上半条 + chunk id 0x00 格）；
    part 1（右半，地形整幅上移 16px）：只清掉上半条轨迹的格子。
    返回需要清零的矩形 [(x0, y0, x1, y1), ...]（图像坐标，相对本 part 的 W×H）。"""
    if not cm:
        return []
    cm0 = cm - 0x08000000
    stride, null_id, w, h = rom.data[cm0], rom.data[cm0 + 1], rom.data[cm0 + 2], rom.data[cm0 + 3]
    if cm0 + 4 + stride * h > rom.n:
        return []
    ids = rom.data[cm0 + 4: cm0 + 4 + stride * h]
    comp = {}
    comps = []
    for y in range(h):
        for x in range(w):
            if (x, y) in comp or ids[y * stride + x] in (null_id, 0):
                continue
            k = len(comps)
            cells = [(x, y)]
            comp[(x, y)] = k
            stack = [(x, y)]
            while stack:
                cx, cy = stack.pop()
                for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1)):
                    nx, ny = cx + dx, cy + dy
                    if 0 <= nx < w and 0 <= ny < h and (nx, ny) not in comp and ids[ny * stride + nx] not in (null_id, 0):
                        comp[(nx, ny)] = k
                        cells.append((nx, ny))
                        stack.append((nx, ny))
            comps.append(cells)
    if len(comps) < 2:
        return []
    comps.sort(key=lambda cs: (min(y for _, y in cs), min(x for x, _ in cs)))
    top_k = comp[comps[0][0]]
    dy = 16 * part
    rects = []
    for cy in range(h):
        for cx in range(w):
            cid = ids[cy * stride + cx]
            k = comp.get((cx, cy))
            if part == 0:
                if k == top_k or cid == 0:
                    continue
                rects.append((cx * 240, cy * 160, cx * 240 + 240, cy * 160 + 160))
            else:
                if k != top_k:
                    continue
                rects.append((cx * 240, cy * 160 - dy, cx * 240 + 240, cy * 160 - dy + 160))
    return rects


_TM_LAYOUT_CACHE = {}


def _stage_terrain_tilemap(rom, tiles_addr, chunks_addr, nmeta, gfx, to, tshift, tw, th, cm, null_mid, shifts, pair_fix=None):
    """按 metatile tilemap 渲染地形层（用 STAGE_TILEMAP_RENDER 的 stage）：
    1) 铺 ChunkMap1（null 块填 null 块第一个 metatile id）
    2) 按 shifts 做 TileShift（复制 metatile id，不是像素）
    3) 每个 metatile 所在 chunk 的 tilesetOffset pair 上色（tile<512 → tileset[0]，≥512 → tileset[1]）
    优化：tm / pair 网格 / (pair,mid) 唯一块索引按参数缓存（换调色板帧时只重算上色），
    上色用 numpy 取块拼接，不再逐 metatile 循环。"""
    cm0 = cm - 0x08000000
    data = rom.data
    stride, null_id, w, h = data[cm0], data[cm0 + 1], data[cm0 + 2], data[cm0 + 3]
    TW, TH = w * 15, h * 10
    pk = (id(rom), tiles_addr, chunks_addr, cm, tw, th, tshift, tuple(shifts or ()),
          tuple(tuple(x) for x in pair_fix) if pair_fix else (), null_mid)
    lay = _TM_LAYOUT_CACHE.get(pk)
    if lay is None:
        ids = data[cm0 + 4: cm0 + 4 + stride * h]
        tm = np.full((TH, TW), null_mid, dtype=np.int32)
        for cy in range(h):
            for cx in range(w):
                cid = ids[cy * stride + cx]
                if cid == null_id:
                    continue
                co = chunks_addr + cid * 300
                if co + 300 > rom.n:
                    continue
                blk0 = np.frombuffer(data, dtype='<u2', count=150, offset=co)
                tm[cy * 10:cy * 10 + 10, cx * 15:cx * 15 + 15] = blk0.reshape(10, 15)
        for dx, dy, sx, sy, sw, sh in (shifts or ()):
            tm[dy:dy + sh, dx:dx + sw] = tm[sy:sy + sh, sx:sx + sw].copy()
        # tilesetOffset pair：每 chunk 格 1 字节（行 stride = 1<<tshift，表外沿用最后一行）
        rows = []
        for cy in range(h):
            r = cy if cy < th else th - 1
            off = to + 4 + (r << tshift)
            row = np.frombuffer(data, dtype=np.uint8, count=min(tw, w), offset=off)
            if w > tw:
                row = row[np.minimum(np.arange(w), tw - 1)]
            rows.append(row.copy())
        pc = np.stack(rows)
        if pair_fix:
            for x0, y0, x1, y1, fp in pair_fix:
                xs0, ys0 = max(0, x0), max(0, y0)
                xs1, ys1 = min(w, x1), min(h, y1)
                if xs1 > xs0 and ys1 > ys0:
                    pc[ys0:ys1, xs0:xs1] = fp
        pg = np.repeat(np.repeat(pc, 10, axis=0), 15, axis=1)
        key = pg.astype(np.int32) * 65536 + tm
        uniq, inv = np.unique(key.ravel(), return_inverse=True)
        lay = (int(uniq.size), (uniq // 65536).tolist(), (uniq % 65536).tolist(), inv.reshape(TH, TW))
        _TM_LAYOUT_CACHE[pk] = lay
    nuniq, pair_of, mid_of, blk = lay
    H, W = TH * 16, TW * 16
    pal_cache = {}

    def full_pal(pair):
        full = pal_cache.get(pair)
        if full is not None:
            return full
        A = gfx[pair >> 4] if (pair >> 4) < len(gfx) else None
        B = gfx[pair & 0xF] if (pair & 0xF) < len(gfx) else None
        full = np.zeros(256, dtype=np.uint32)
        for g in (A, B):
            if not g or not g.get('pal'):
                continue
            b0 = g['dst'] * 16
            for i, c in enumerate(g['pal']):
                if b0 + i < 256:
                    full[b0 + i] = c[0] | (c[1] << 8) | (c[2] << 16) | 0xFF000000
        pal_cache[pair] = full
        return full

    arrs = np.zeros((nuniq, 16, 16), dtype=np.uint32)
    msks = np.zeros((nuniq, 16, 16), dtype=bool)
    for i in range(nuniq):
        pair = pair_of[i]
        mid = mid_of[i]
        A = gfx[pair >> 4] if (pair >> 4) < len(gfx) else None
        B = gfx[pair & 0xF] if (pair & 0xF) < len(gfx) else None
        idx, imk = _meta_index_block(rom, tiles_addr, nmeta, A, B, pair, mid)
        if idx is None:
            continue
        arrs[i] = full_pal(pair)[idx]
        msks[i] = imk
    canvas = np.where(msks[blk], arrs[blk], np.uint32(0))
    canvas = canvas.transpose(0, 2, 1, 3).reshape(H, W)
    rgba = np.empty((H, W, 4), dtype=np.uint8)
    rgba[..., 0] = canvas & 0xFF
    rgba[..., 1] = (canvas >> 8) & 0xFF
    rgba[..., 2] = (canvas >> 16) & 0xFF
    rgba[..., 3] = canvas >> 24
    return Image.fromarray(rgba, 'RGBA')


def _layer_pieces(im, cell=32):
    """把一层里互不相连的内容块切开（按 cell px 网格做 8 邻域连通），返回每块的 bbox 裁图列表（从上到下、从左到右）。"""
    a = np.array(im.getchannel('A')) > 0
    H, W = a.shape
    ch, cw = (H + cell - 1) // cell, (W + cell - 1) // cell
    grid = np.zeros((ch, cw), dtype=bool)
    for gy in range(ch):
        for gx in range(cw):
            if a[gy * cell:(gy + 1) * cell, gx * cell:(gx + 1) * cell].any():
                grid[gy, gx] = True
    seen = np.zeros_like(grid)
    res = []
    for sy in range(ch):
        for sx in range(cw):
            if not grid[sy, sx] or seen[sy, sx]:
                continue
            stack = [(sy, sx)]
            seen[sy, sx] = True
            cells = []
            while stack:
                cy, cx = stack.pop()
                cells.append((cy, cx))
                for dy, dx in ((-1, 0), (1, 0), (0, -1), (0, 1)):
                    ny, nx = cy + dy, cx + dx
                    if 0 <= ny < ch and 0 <= nx < cw and grid[ny, nx] and not seen[ny, nx]:
                        seen[ny, nx] = True
                        stack.append((ny, nx))
            ys = [c[0] for c in cells]
            xs = [c[1] for c in cells]
            y0, y1 = min(ys) * cell, min(H, (max(ys) + 1) * cell)
            x0, x1 = min(xs) * cell, min(W, (max(xs) + 1) * cell)
            yy, xx = np.nonzero(a[y0:y1, x0:x1])
            if len(yy) == 0:
                continue
            bb = (x0 + int(xx.min()), y0 + int(yy.min()), x0 + int(xx.max()) + 1, y0 + int(yy.max()) + 1)
            res.append((bb, im.crop(bb)))
    res.sort(key=lambda t: (t[0][1] // 160, t[0][0]))
    return [p for _, p in res]


def export_stage_maps(rom, out_dir, log=print, only=None, bg_dir=None):
    """关卡全图：把 terrain（ChunkMap1）、layer1（ChunkMap2）、layer2（ChunkMap3）三层
    chunk map 按游戏的 BG 优先级合成到同一张图（画顺序：prio 从大到小，同 prio 时 BG 号大的在后）。
    画布尺寸 = terrain 的 w×h，层尺寸不足时锚到左上角，超出时裁掉。

    对照反编译（src/world.c / layer_renderer.c / map_data.h）的要点：
      * ChunkMap 每行有 pad：chunk id 用 cy*stride+cx 取（stride 可 > width，冰基地 64/48 等）。
      * 每格用 chunkBehavior（u16 表，8 字节头）查三层各自的 bgFns 下标：
        nibble=0 层关闭；下标不在 gen 集合里的是特殊绘制（bg map / 特殊效果），都不画 chunk map；
        只有 MapLayer_DrawGeneral（或内部调用它）的格子才画该层 chunk map。
        表外的格子沿用最后一个有效值（clamp）。
      * terrain 的 nullID 块在游戏里用 chunks[nullID][0] 这一个 metatile 铺满整块（不总是透明）。
      * layer1/2 直接按 chunks[cid] 画（含 cid==nullID 的块）。
      * tilesetOffset 只在 w×h 内有效；表外的 chunk 沿用上一个图块集，这里按同列向上一行取。
      * 每个 chunk 用 pair 字节：tile<512 → tileset[0]（高 4 位），tile>=512 → tileset[1]（低 4 位）。
      * 纯 bg 层（如 ocean 的水面 45/46、远景 56/57）不走 chunk map，另在 stage_bg 导出；
        视差层（scrollRate != 256）这里按 chunk 坐标放置，不还原视差。
      * stage0 (ST_NONE) 的 gStageTileDatas[0] 只有 4 个 metatile / 1 个 chunk，占位数据，不导出。
    """
    os.makedirs(out_dir, exist_ok=True)
    made = 0
    for sid, (name, tkey, cms, to, prios, beh_addr, gen, para) in enumerate(STAGE_MAPS):
        if name == 'stage0':
            continue
        if only and name not in ((only,) if isinstance(only, str) else only):
            continue
        base = STAGE_MAP_TABLE + sid * 12
        tiles_addr = base + rom.u32(base)
        attrs_addr = base + rom.u32(base + 4)
        chunks_addr = base + rom.u32(base + 8)
        nmeta = (attrs_addr - tiles_addr) // 8 if attrs_addr > tiles_addr else 0
        if nmeta <= 0:
            nmeta = 1 << 16
        to -= 0x08000000
        if to + 4 > rom.n:
            continue
        tshift, tw, th = rom.data[to], rom.data[to + 2], rom.data[to + 3]
        if not (1 <= tw <= 128 and 1 <= th <= 64):
            tshift, tw, th = 0, 1, 1
        gfx = [_stage_gfx(rom, a) for a in (dict(STAGE_TILESET_ADDRS).get(tkey) or [])]
        for _pid in STAGE_MAP_STATIC_PANIM.get(name, ()):
            _p = panim_load(rom, _pid)
            if not _p or not _p.get('colors'):
                continue
            for g in gfx:
                if g is None or not g.get('pal'):
                    continue
                _pal = list(g['pal'])
                _d0 = g.get('dst', 0)
                _lo = _p['start_raw']
                for _k, _c in enumerate(_p['colors'][0]):
                    _j = _lo + _k - _d0 * 16
                    if 0 <= _j < len(_pal):
                        _pal[_j] = _u16_rgba(_c)
                g['pal'] = _pal
        for g in gfx:
            if g is not None:
                g['nib'] = _nibble_tiles(g) if g.get('bpp', 4) == 4 and len(g['tiles']) >= 32 else None
        cm0 = cms[0] - 0x08000000
        if cm0 + 4 > rom.n:
            continue
        W0, H0 = rom.data[cm0 + 2], rom.data[cm0 + 3]
        if not (1 <= W0 <= 128 and 1 <= H0 <= 64):
            continue
        W, H = W0 * 240, H0 * 160
        wrap_w = STAGE_WRAP_X.get(name, W0)
        if wrap_w > W0:
            W = wrap_w * 240
        meta_cache = {}
        pal_cache = {}
        null_mid = -1
        n0 = rom.data[cm0 + 1]
        np0 = chunks_addr + n0 * 300
        if np0 + 2 <= rom.n:
            null_mid = rom.u16(np0)
        if name in STAGE_TILEMAP_RENDER:
            # 游戏的 layer 例程是按 viewport 左上角 chunk 选的，不是逐格；这些 stage 把 nibble 0 的格子也画上
            # （missile_factory：layer1 的 nibble0 格 = 列 9..16 行 1..9 的斜向火箭/发射架，layer2 的 nibble0 格 = 0D 橙色背景左半）
            draw_set = set(gen) | {0}
        elif name in STAGE_PARA_DRAW:
            draw_set = set(gen)
        else:
            draw_set = set(gen) - set(para)
        beh = None
        ba = beh_addr - 0x08000000
        if 0 <= ba < rom.n - 8:
            bshift = rom.u16(ba)
            beh = (ba, bshift, rom.u16(ba + 4), rom.u16(ba + 6))
        parts_n = STAGE_SPLIT.get(name, 1)
        part_out = []
        for part in range(parts_n):
            terrain_pair_fn = (lambda cx, cy, p=part: 32 * p) if parts_n > 1 else None
            layers = []

            def _prep_layer(im, li):
                if im is None:
                    return None
                if parts_n > 1 and li > 0 and im.size[0] > W:
                    # 层 chunk map 是 64 宽：第 part 半取 cols part*32..(part+1)*32
                    im = im.crop((part * W, 0, (part + 1) * W, im.size[1]))
                if im.size[0] > W or im.size[1] > H:
                    im = im.crop((0, 0, min(im.size[0], W), min(im.size[1], H)))
                if li == 0 and name in STAGE_INIT_SHIFTS:
                    # 地图初始化时 game 会 ShiftTiles 重排 tilemap 的一部分（dst_x, dst_y, src_x, src_y, w, h，单位 tile=16px）
                    im = im.copy()
                    for dx, dy, sx, sy, sw, sh in STAGE_INIT_SHIFTS[name]:
                        reg = im.crop((sx * 16, sy * 16, (sx + sw) * 16, (sy + sh) * 16))
                        im.paste(reg, (dx * 16, dy * 16))
                if li == 0 and part > 0:
                    # 逻辑右半复用 32 格宽的地形 ChunkMap1：引擎的 gWorld.map.tilemap 只有 W0*15=480 列（tilemap[0]=480），
                    # 右半读到 t.x=480+x' → index = 2 + x' + (t.y+1)*480 → 同一张地图往下错 1 行（画面整幅上移 1 tile=16px）；
                    # 底部 16px 落在 tilemap 外（=0 = 空白）。part=1 就是上移 16px。
                    shifted = Image.new('RGBA', im.size, (0, 0, 0, 0))
                    sy = 16 * part
                    shifted.paste(im.crop((0, sy, im.width, im.height)), (0, 0))
                    im = shifted
                return im

            if name in STAGE_TILEMAP_RENDER:
                im = _stage_terrain_tilemap(rom, tiles_addr, chunks_addr, nmeta, gfx, to, tshift, tw, th,
                                            cms[0], null_mid, STAGE_INIT_SHIFTS.get(name, []),
                                            STAGE_TILEMAP_PAIR_FIX.get(name))
                if im is not None:
                    if im.size[0] > W or im.size[1] > H:
                        im = im.crop((0, 0, min(im.size[0], W), min(im.size[1], H)))
                    layers.append((prios[0], 0, im))

            for li, cm in ([(1, cms[1]), (2, cms[2])] if name in STAGE_TILEMAP_RENDER else enumerate(cms)):
                split = STAGE_LAYER_PRIO_SPLIT.get(name, {}).get(li)
                if split:
                    # 该层不同 nibble 的格子游戏里优先度不同（LayerNUpdate 里改 BGCNT_PRIORITY）→ 分组渲染、各自给 prio
                    for nib, pv in split.items():
                        im = _stage_layer_image(rom, tiles_addr, chunks_addr, nmeta, gfx, to, tshift, tw, th,
                                                cm, li == 0, null_mid, meta_cache, pal_cache,
                                                beh=beh, layer_idx=li, draw_set={nib},
                                                strict_fit=(name in STAGE_STRICT_FIT),
                                                pair_col_fn=(terrain_pair_fn if li == 0 else None),
                                        pair_fix=STAGE_LAYER_PAIR_FIX.get(name, {}).get(li))
                        im = _prep_layer(im, li)
                        if im is not None:
                            layers.append((pv, li, im))
                    continue
                im = _stage_layer_image(rom, tiles_addr, chunks_addr, nmeta, gfx, to, tshift, tw, th,
                                        cm, li == 0, null_mid, meta_cache, pal_cache,
                                        beh=beh, layer_idx=li, draw_set=draw_set,
                                        strict_fit=(name in STAGE_STRICT_FIT),
                                        pair_col_fn=(terrain_pair_fn if li == 0 else None),
                                        pair_fix=STAGE_LAYER_PAIR_FIX.get(name, {}).get(li))
                im = _prep_layer(im, li)
                if im is None:
                    continue
                layers.append((prios[li], li, im))
            if not layers:
                part_out.append(None)
                continue
            layers.sort(key=lambda t: (t[0], t[1]), reverse=True)
            if name in STAGE_SPLIT_LAYERS:
                for pr, li, im in layers:
                    if li == 0:
                        im.save(os.path.join(out_dir, '%02d_%s.png' % (sid, name)))
                        made += 1
                    elif bg_dir:
                        # 其它层：按连通块切开，一块一个文件（<stage>_L<层>_<序号>.png）
                        skip = STAGE_PARA_PIECE_SKIP.get(name, ())
                        for i, piece in enumerate(_layer_pieces(im), 1):
                            if (li, i) in skip:
                                continue
                            piece.save(os.path.join(bg_dir, '%s_L%d_%d.png' % (name, li, i)))
                            made += 1
                part_out.append(None)
                continue
            out = Image.new('RGBA', (W, H), (0, 0, 0, 0))
            for _, _, im in layers:
                out.alpha_composite(im, (0, 0))
            if name in STAGE_TRACK_SPLIT:
                # 地形 chunk map 里两条轨迹（上下对角线）：左半只保上半条 + chunk 0x00 格，右半只保下半条
                for (zx0, zy0, zx1, zy1) in _stage_track_zero_rects(rom, cms[0], part):
                    zx0, zy0 = max(0, zx0), max(0, zy0)
                    zx1, zy1 = min(W, zx1), min(H, zy1)
                    if zx1 > zx0 and zy1 > zy0:
                        out.paste((0, 0, 0, 0), (zx0, zy0, zx1, zy1))
            if name in STAGE_TRIM:
                x0, y0, x1, y1 = STAGE_TRIM[name]
                out = out.crop((x0 * 240, y0 * 160, x1 * 240, y1 * 160))
            part_out.append(out)
        valid = [im for im in part_out if im is not None]
        if not valid:
            continue
        # 多段关卡（snowy_plains 左右两半）合成一张：左半在 0..W，右半接在 W..2W
        if len(valid) == 1:
            merged = valid[0]
        else:
            merged = Image.new('RGBA', (W * len(valid), H), (0, 0, 0, 0))
            for i, im in enumerate(valid):
                merged.paste(im, (i * W, 0))
        if name in STAGE_BBOX_CROP:
            bb = merged.getchannel('A').getbbox()
            if bb:
                merged = merged.crop(bb)
        fn = '%02d_%s.png' % (sid, name)
        merged.save(os.path.join(out_dir, fn))
        made += 1
    log('  stage maps: %d' % made)
    return made


# 反编译里用 CpuFastCopy 把两张 bg map 拼成一屏的图层：
#   TXT256x512（上下拼，256×512）：ocean 45+46 / 43+44 / 57+56；ice_base 63+64；
#     sunken_library 67+68 / 69+70；giant_elevator 96+95 / 91+93
#   TXT512x256（左右拼，512×h）：missile_factory 81+82；resistance_base 58+59
# 63+64（ice_base）、96+95（giant_elevator）的堆叠图已单独拆成 _L1/_L2 分块，不再输出
BG_STACK_V = [(45, 46), (43, 44), (57, 56), (67, 68), (69, 70), (91, 93)]
BG_STACK_H = [(81, 82), (58, 59)]
# 视差层/分层切块后不输出的块：(stage) -> {(层, 序号)}，序号同 _layer_pieces 排序（从上到下、从左到右）
#   weil_labo 的大块背景/重复块不需要；missile_factory layer1 的 5~7（3 个区画门）不需要
STAGE_PARA_PIECE_SKIP = {
    'weil_labo': {(1, 1), (1, 2), (1, 3), (1, 5), (2, 1), (2, 2), (2, 3)},
    'missile_factory': {(1, 5), (1, 6), (1, 7)},
}
# 47..54 是火山喷发 8 帧，已在 stage_anim/volcano_eruption 输出，stage_bg 不重复
BG_SKIP = {47, 48, 49, 50, 51, 52, 53, 54}

# 火山外侧远景（Volcano_Layer4Draw，bgFns 4）：ChunkMap2 + 火山 tileset，游戏里是视差滚动层
# （scrollRate 0x40, scrollOffset (0xcc, 0x168/0x348)），不是 terrain 常驻画面，
# 所以 02_volcano.png 里没有它，stage_bg 也没有（47..54 只是火山内部的喷发 tilemap）。
# 这层按 chunk 坐标渲染后分 5 段场景（x0, y0, x1, y1 为 chunk 格，不含右/下）：
#   1 海上基地外观：静态 → stage_bg
#   2 火山口 + 管道：chunk (6..7,2..3)，用的是 ANIM_ERUPTION 的 32 个图块（VRAM 704..735 = tileset1 本地 192..223），
#     这些格 layer1 nibble = 5（Volcano_Layer5Draw 每帧 LOAD_ANIM_TILES(ANIM_ERUPTION, 帧)）→ 7 帧动画
#   3 熔岩带：chunk (14..21,3)，2/3 图块是 ANIM_LAVA0（VRAM 302..319，tileset0 本地 302..319）→ 5 帧
#   4 熔岩河 + 平台：chunk (23..30,2..3)，(26..29,3) 是 ANIM_LAVA0（pair 0x32 → tileset0 = volcano[3]）→ 5 帧
#   5 铁桥 + 分叉熔岩：chunk (40..44,2..3)，ANIM_LAVA_RIVER（VRAM 32..95，tileset0 = volcano[5] 本地 32..95）→ 4 帧
VOLCANO_PARA_BG = [
    ('volcano_bg_1_seabase', (1, 2, 3, 4)),
]
# (目录名, chunk 矩形, 要替换的 tileset 下标列表, 动画名)
# 注意：map2d 的动画（props bit0=1，如 ANIM_LAVA_RIVER：rowsize 512 → 16 个/行）在 VRAM 里是行距 32 tile 摆的，
# 不是连续的 32..95，而是 32..47 / 64..79 / 96..111 / 128..143（见 _anim_vram_map）
VOLCANO_PARA_ANIMS = [
    ('volcano_crater_eruption', (6, 2, 8, 4), [1], 'ANIM_ERUPTION'),
    ('volcano_lava_strips', (13, 2, 23, 4), [0], 'ANIM_LAVA0'),
    ('volcano_lava_river', (23, 2, 31, 4), [3, 0], 'ANIM_LAVA0'),
    ('volcano_lava_bridges', (39, 2, 46, 4), [5], 'ANIM_LAVA_RIVER'),
]


def _volcano_para_ctx(rom):
    """火山 stage 的 chunk map 上下文（给视差层渲染用）"""
    sid, rec = 0, None
    for i, r in enumerate(STAGE_MAPS):
        if r[0] == 'volcano':
            sid, rec = i, r
            break
    if rec is None:
        return None
    name, tkey, cms, to, prios, beh_addr, gen, para = rec
    base = STAGE_MAP_TABLE + sid * 12
    tiles_addr = base + rom.u32(base)
    attrs_addr = base + rom.u32(base + 4)
    chunks_addr = base + rom.u32(base + 8)
    nmeta = (attrs_addr - tiles_addr) // 8
    gfx = [_stage_gfx(rom, a) for a in (dict(STAGE_TILESET_ADDRS).get(tkey) or [])]
    for g in gfx:
        if g is not None:
            g['nib'] = _nibble_tiles(g) if g.get('bpp', 4) == 4 and len(g['tiles']) >= 32 else None
    to -= 0x08000000
    tshift, tw, th = rom.data[to], rom.data[to + 2], rom.data[to + 3]
    return tiles_addr, chunks_addr, nmeta, gfx, to, tshift, tw, th, cms


def _volcano_para_render(rom, ctx, patches=None):
    """渲染火山视差层（ChunkMap2，不按 nibble 过滤）。
    patches = [(tileset 下标, [(本地图块下标, 32 字节图块), ...])]：把动画帧图块替换进对应 tileset
    后重算 nib 再画（位置由 chunk map 的 metatile 决定）。"""
    tiles_addr, chunks_addr, nmeta, gfx, to, tshift, tw, th, cms = ctx
    if patches:
        gfx = list(gfx)
        for ts_idx, subs in patches:
            g_src = gfx[ts_idx] if 0 <= ts_idx < len(gfx) else None
            if g_src is None or not subs:
                continue
            tiles = bytearray(g_src['tiles'])
            n = len(tiles) // 32
            changed = False
            for local_idx, tb in subs:
                if 0 <= local_idx < n:
                    tiles[local_idx * 32:(local_idx + 1) * 32] = tb[:32]
                    changed = True
            if not changed:
                continue
            g2 = dict(g_src)
            g2['tiles'] = bytes(tiles)
            g2['nib'] = _nibble_tiles(g2)
            gfx[ts_idx] = g2
    return _stage_layer_image(rom, tiles_addr, chunks_addr, nmeta, gfx, to, tshift, tw, th,
                              cms[1], False, -1, {}, {}, None, 0, None)


def _anim_vram_map(rom, p, g):
    """动画帧图块在 VRAM 里的摆放：返回 {VRAM tile 号: 源图块下标}。
    Graphic.props bit0 = map2d：每行按 rowsize/32 个图块排，但 VRAM 里行距是 32 个 tile
    （LoadGraphic: dst += tilesize<<5 即 32 个 32B tile）；否则是线性（g.tile + i）。"""
    nt = len(g['tiles']) // 32
    props = rom.u16(p + 10)
    vmap = {}
    if props & 1:
        tpr = max(1, (g.get('row', 0) or 0) // 32)
        for k in range(nt):
            vmap[g['tile'] + (k // tpr) * 32 + (k % tpr)] = k
    else:
        for k in range(nt):
            vmap[g['tile'] + k] = k
    return vmap


def export_volcano_parallax_bg(rom, out_dir, log=print):
    """导出火山外侧远景层（ChunkMap2 / bgFns 4）里的静态场景（海上基地）。"""
    ctx = _volcano_para_ctx(rom)
    if ctx is None:
        return 0
    im = _volcano_para_render(rom, ctx)
    if im is None:
        return 0
    made = 0
    for nm, (x0, y0, x1, y1) in VOLCANO_PARA_BG:
        c = im.crop((x0 * 240, y0 * 160, x1 * 240, y1 * 160))
        bb = c.getchannel('A').getbbox()
        if bb is None:
            continue
        if bb != (0, 0, c.width, c.height):
            c = c.crop(bb)
        c.save(os.path.join(out_dir, nm + '.png'))
        made += 1
    log('  volcano parallax bg: %d' % made)
    return made


def export_volcano_parallax_anims(rom, out_dir, log=print):
    """火山外侧远景层里含 ANIM_* 图块的 4 段场景（火山口喷发/熔岩带/熔岩河/铁桥熔岩）：
    每帧按动画帧图块的 VRAM 摆放（map2d 行距 32 tile，不是线性）替换进对应 tileset 后渲染整层，
    裁到所有帧的并集 bbox，输出 <out_dir>/<名>/frame_XX.png。"""
    ctx = _volcano_para_ctx(rom)
    if ctx is None:
        return 0
    gfx = ctx[3]
    anims = {nm: (start, cnt) for nm, start, cnt, stg in TILESET_ANIMS if stg == 'volcano'}
    made = 0
    for name, (x0, y0, x1, y1), ts_list, anim in VOLCANO_PARA_ANIMS:
        if anim not in anims:
            continue
        start, cnt = anims[anim]
        rect = (x0 * 240, y0 * 160, x1 * 240, y1 * 160)
        frames = []
        for i in range(cnt):
            p = TILESET_ANIM_TABLE + (start + i) * 20
            g = rom._gfx_entry(p)
            if g is None:
                continue
            vmap = _anim_vram_map(rom, p, g)
            patches = []
            for tsi in ts_list:
                g_src = gfx[tsi] if 0 <= tsi < len(gfx) else None
                if g_src is None:
                    continue
                base = g_src.get('tile', 0)
                subs = [(vram - base, g['tiles'][k * 32:(k + 1) * 32]) for vram, k in vmap.items()]
                patches.append((tsi, subs))
            im = _volcano_para_render(rom, ctx, patches=patches)
            if im is None:
                continue
            frames.append(im.crop(rect))
        bbs = [f.getchannel('A').getbbox() for f in frames]
        bbs = [b for b in bbs if b]
        if not bbs:
            continue
        ub = (min(b[0] for b in bbs), min(b[1] for b in bbs),
              max(b[2] for b in bbs), max(b[3] for b in bbs))
        d = os.path.join(out_dir, name)
        os.makedirs(d, exist_ok=True)
        for i, f in enumerate(frames):
            f.crop(ub).save(os.path.join(d, 'frame_%02d.png' % i))
            made += 1
    log('  volcano parallax anims: %d' % made)
    return made


def export_stage_parallax(rom, bg_dir, anim_dir, log=print):
    """各 stage 的视差层（bgFns ∈ gen∩para：UPDATE 改 scrollRate/scrollOffset，DRAW 仍是 DrawGeneral 的 chunk map）。
    这些格子不进关卡全图（missile_factory 除外），也不在 stage_bg 的 BG tilemap / stage_anim 里：
      bg_dir    静态的：volcano_bg_1_seabase.png、其他 stage 的 <stage>_L1.png / <stage>_L2.png（bbox 裁好），
                直接放 stage_bg/ 根下，不套子文件夹
      anim_dir  含 ANIM_* 图块的 4 段火山视差动画分帧（volcano_crater_eruption/ 等）→ 放 stage_anim/ 下
    注：部分格子含 ANIM_* 图块（ice_base 管线 / old_residential 蘑菇 / ocean 水族箱·螺旋桨 / repair_factory
    ANIM_FACTORY92），目前先按基础图块静态导出。"""
    os.makedirs(bg_dir, exist_ok=True)
    os.makedirs(anim_dir, exist_ok=True)
    made = 0
    made += export_volcano_parallax_bg(rom, bg_dir, log=log)
    made += export_volcano_parallax_anims(rom, anim_dir, log=log)
    for sid, (name, tkey, cms, to, prios, beh_addr, gen, para) in enumerate(STAGE_MAPS):
        if name in ('stage0', 'volcano', 'missile_factory'):
            continue
        ds = set(gen) & set(para)
        if not ds:
            continue
        base = STAGE_MAP_TABLE + sid * 12
        tiles_addr = base + rom.u32(base)
        attrs_addr = base + rom.u32(base + 4)
        chunks_addr = base + rom.u32(base + 8)
        nmeta = (attrs_addr - tiles_addr) // 8
        gfx = [_stage_gfx(rom, a) for a in (dict(STAGE_TILESET_ADDRS).get(tkey) or [])]
        for g in gfx:
            if g is not None:
                g['nib'] = _nibble_tiles(g) if g.get('bpp', 4) == 4 and len(g['tiles']) >= 32 else None
        to -= 0x08000000
        tshift, tw, th = rom.data[to], rom.data[to + 2], rom.data[to + 3]
        ba = beh_addr - 0x08000000
        beh = (ba, rom.u16(ba), rom.u16(ba + 4), rom.u16(ba + 6))
        cm0 = cms[0] - 0x08000000
        null_mid = rom.u16(chunks_addr + rom.data[cm0 + 1] * 300)
        for li in (1, 2):
            im = _stage_layer_image(rom, tiles_addr, chunks_addr, nmeta, gfx, to, tshift, tw, th,
                                    cms[li], False, null_mid, {}, {},
                                    beh=beh, layer_idx=li, draw_set=ds, strict_fit=False)
            if im is None:
                continue
            pcs = _layer_pieces(im)
            if not pcs:
                continue
            if len(pcs) == 1:
                pcs[0].save(os.path.join(bg_dir, '%s_L%d.png' % (name, li)))
                made += 1
            else:
                skip = STAGE_PARA_PIECE_SKIP.get(name, ())
                for i, piece in enumerate(pcs, 1):
                    if (li, i) in skip:
                        continue
                    piece.save(os.path.join(bg_dir, '%s_L%d_%d.png' % (name, li, i)))
                    made += 1
    log('  stage parallax: %d' % made)
    return made


# ---- 滚动/扫描线滚动类背景的“帧”（没有离散 ROM 帧，按游戏里的每帧位移生成） ----
#   076 BG_WEIL_LABO_76：WeilLabo_Layer7Update（OMEGA1_DEFEATED 后）每帧 SHADOW_BGVOFS += 4，
#       256×256 的 32×32 tilemap 循环 → 64 帧一循环（每帧内容上移 4px）
#   040 BG_SPACECRAFT_OUTSIDE_40：Spacecraft_Layer2Update 每帧 frameCounter++；
#       Spacecraft_Layer2Draw 用 raster DMA 逐扫描线设 BG3HOFS/HOFS：下面 3 带是相机视差的斜线，
#       上面 5 条云带 x = (frameCounter >> 1..5) + (view.x >> 2..6) → 云带以 1/2..1/32 px/帧向右漂。
#       取 viewport (0, 1600)（序章雪坡上的相机 y）、frameCounter 步进 16（最快云带 8px/帧）→ 32 帧
SCROLL_ANIM_DEFS = {
    'weil_labo_76_scroll': (76, 'weil_labo', 64,
                            {'kind': 'vscroll', 'step': 4}),
    'spacecraft_outside_clouds': (40, 'snow', 32,
                                  {'kind': 'raster', 'fc_step': 16, 'vx': 0, 'vy': 1600}),
    # 注：041 BG_SPACECRAFT_SNOWFALL_41 不按滚动背景出帧 —— spacecraft 最右上角的动画是那两间机房的
    # 调色板动画（见 STAGE_MAP_PAL_ANIMS：spacecraft_engine_rooms_glow / _core）
}


def _spacecraft_outside_raster(vx, vy, fc):
    """照 decomp 的 Spacecraft_Layer2Draw 生成 160 条扫描线的 u32 值 (vofs << 16) | hofs。"""
    buf = [0] * 160
    i = 159
    x = vx >> 1
    y = ((vy - 1440) >> 3) + 19
    while i >= 0 and y + i > 128:
        buf[i] = (y << 16) | (x & 0xFFFF); i -= 1
    x = vx >> 2
    y = ((vy - 1440) >> 4) + 28
    while i >= 0 and y + i > 128:
        buf[i] = ((128 - i) << 16); i -= 1
    while i >= 0 and y + i > 119:
        buf[i] = (y << 16) | (x & 0xFFFF); i -= 1
    x = vx >> 3
    y = ((vy - 1440) >> 5) + 32
    while i >= 0 and y + i > 119:
        buf[i] = ((119 - i) << 16); i -= 1
    while i >= 0 and y + i > 112:
        buf[i] = (y << 16) | (x & 0xFFFF); i -= 1
    end = i
    x = (fc >> 1) + (vx >> 2)
    y = ((vy - 1280) >> 4) + 24
    i = 0
    while i <= end and y + i < 39:
        buf[i] = (y << 16) | (x & 0xFFFF); i += 1
    x = (fc >> 2) + (vx >> 3)
    y = ((vy - 1280) >> 5) + 24
    while i <= end and y + i < 39:
        buf[i] = ((39 - i) << 16) | (x & 0xFFFF); i += 1
    while i <= end and y + i < 53:
        buf[i] = (y << 16) | (x & 0xFFFF); i += 1
    x = (fc >> 3) + (vx >> 4)
    y = ((vy - 1280) >> 6) + 24
    while i <= end and y + i < 53:
        buf[i] = ((53 - i) << 16) | (x & 0xFFFF); i += 1
    while i <= end and y + i < 64:
        buf[i] = (y << 16) | (x & 0xFFFF); i += 1
    x = (fc >> 4) + (vx >> 5)
    y = ((vy - 1280) >> 7) + 24
    while i <= end and y + i < 64:
        buf[i] = ((64 - i) << 16) | (x & 0xFFFF); i += 1
    while i <= end and y + i < 72:
        buf[i] = (y << 16) | (x & 0xFFFF); i += 1
    x = (fc >> 5) + (vx >> 6)
    y = ((vy - 1280) >> 8) + 24
    while i <= end and y + i < 72:
        buf[i] = ((72 - i) << 16) | (x & 0xFFFF); i += 1
    while i <= end and y + i < 84:
        buf[i] = (y << 16) | (x & 0xFFFF); i += 1
    while i <= end:
        buf[i] = ((114 - i) << 16); i += 1
    return buf


def export_scroll_bg_anims(rom, anim_dir, log=print):
    """滚动类背景动画（见 SCROLL_ANIM_DEFS）的帧输出到 stage_anim/<名>/frame_XX.png。"""
    os.makedirs(anim_dir, exist_ok=True)
    made = 0
    for name, (bgidx, tkey, nframes, opt) in SCROLL_ANIM_DEFS.items():
        im = compose_stage_map(rom, bgidx, tkey)
        if im is None:
            continue
        a = np.array(im.convert('RGBA'))
        H, W = a.shape[:2]
        d = os.path.join(anim_dir, name)
        os.makedirs(d, exist_ok=True)
        if opt.get('kind') == 'vscroll':
            # SHADOW_BGVOFS += step 每帧 → 屏幕第 y 行显示源图 (y + vofs) 行 → 内容向上移
            for i in range(nframes):
                off = (opt.get('step', 4) * i) % H
                out = np.roll(a, -off, axis=0)
                Image.fromarray(out, 'RGBA').save(os.path.join(d, 'frame_%02d.png' % i))
                made += 1
        elif opt.get('kind') == 'raster':
            # 240×160 屏窗口：每扫描线按 (hofs, vofs) 采样 256×256 的 tilemap（mod 256）
            vx, vy = opt.get('vx', 0), opt.get('vy', 1600)
            fc_step = opt.get('fc_step', 16)
            xs0 = np.arange(240)
            rows = np.arange(160)[:, None]
            for i in range(nframes):
                buf = _spacecraft_outside_raster(vx, vy, i * fc_step)
                hofs = np.array([v & 0xFFFF for v in buf])[:, None]
                vofs = np.array([(v >> 16) & 0xFFFF for v in buf])[:, None]
                sy = (rows + vofs) % H
                sx = (xs0[None, :] + hofs) % W
                out = a[sy % H, sx % W]
                Image.fromarray(out, 'RGBA').save(os.path.join(d, 'frame_%02d.png' % i))
                made += 1
    log('  scroll bg anims: %d' % made)
    return made


# ---- 调色板动画类的背景帧（背景本身是静态 tilemap，PANIM 改 palette bank 颜色） ----
#   sunken_library：
#     67（水面，全 bank 8） PANIM_150（7 帧，索引 0x83..0x89 旋转）；按 stage_bg 的 067 同样叠
#     半透明（STAGE_BG_ALPHA[67] = 4/16，Layer2Update 的 BLDALPHA (4,12)）
PAL_BG_ANIMS = [
    # 每项：(文件夹名, BG 号, stage tileset key, PANIM 号)
    # 同 STAGE_MAP_PAL_ANIMS 的扫描法（只统计 tile 实际用到的调色板色号，且有帧与静态色不同才导出）
    ('sunken_library_67_water', 67, 'waterside', 150),
    ('sunken_library_71_pal153', 71, 'waterside', 153),
    ('missile_factory_87_pal262', 87, 'missile', 262),
    ('ice_base_63_dome_lights', 63, 'antarctic', 134),
    ('anatre_forest_106_pal222', 106, 'forest', 222),
    ('anatre_forest_107_pal222', 107, 'forest', 222),
    ('anatre_forest_108_pal222', 108, 'forest', 222),
    ('anatre_forest_106_pal223', 106, 'forest', 223),
    ('anatre_forest_107_pal223', 107, 'forest', 223),
    ('anatre_forest_108_pal223', 108, 'forest', 223),
]


def export_pal_bg_anims(rom, anim_dir, log=print):
    made = 0
    for name, bgidx, tkey, pid in PAL_BG_ANIMS:
        p = panim_load(rom, pid)
        if not p or not p.get('colors'):
            continue
        d = os.path.join(anim_dir, name)
        os.makedirs(d, exist_ok=True)
        lo = p['start_raw']
        for fi, cols in enumerate(p['colors']):
            def pal_fix(pal, dst, cols=cols, lo=lo):
                out = list(pal)
                b0 = dst * 16
                for k, c in enumerate(cols):
                    j = lo + k - b0
                    if 0 <= j < len(out):
                        out[j] = _u16_rgba(c)
                return out
            im = compose_stage_map(rom, bgidx, tkey, pal_fix=pal_fix)
            if im is None:
                continue
            if bgidx in STAGE_BG_ALPHA:
                a = im.getchannel('A').point(lambda v: int(round(v * STAGE_BG_ALPHA[bgidx])))
                im.putalpha(a)
            im.save(os.path.join(d, 'frame_%02d.png' % fi))
            made += 1
    log('  palette bg anims: %d' % made)
    return made


# ---- sunken_library：柱子灯单独抠出 ----
# 柱子灯：地图图块 bank5 色 11..15（0x5b..0x5f），PANIM_148（2 帧脚本 2/2 tick：亮暖 (205,156,148)..(222,222,222)
#   ↔ 暗 (164,123,106)..(180,180,180)），16×40 图块（2×5 tile），全图 10 处像素完全相同 → 只导出一份
SUNKEN_PILLAR_LAMP_BOX = (368, 384, 384, 424)
def _stage_map_layer_with_pal(rom, name, layer=0, pals=None, clip=None):
    """指定 stage 的关卡图（合成流水同 stage_maps，不裁边）。
    layer=0：全部层按 prios 合成（同 stage_maps，含 STAGE_TILEMAP_RENDER 的 metatile tilemap 路径）；
    layer=1/2：只渲染该视差层（gen∩para 的格子，同 export_stage_parallax）。
    pals: [(panim, 帧号)] 叠到 tileset 调色板上（调色板动画用），None = 静态。
    clip = (cx0, cy0, cx1, cy1)：裁切格（返回图只含这些格）。"""
    sid = [i for i, r in enumerate(STAGE_MAPS) if r[0] == name][0]
    _nm, tkey, cms, to, prios, beh_addr, gen, para = STAGE_MAPS[sid]
    base = STAGE_MAP_TABLE + sid * 12
    tiles_addr = base + rom.u32(base)
    attrs_addr = base + rom.u32(base + 4)
    chunks_addr = base + rom.u32(base + 8)
    nmeta = (attrs_addr - tiles_addr) // 8
    addrs = dict(STAGE_TILESET_ADDRS).get(tkey) or []
    to2 = to - 0x08000000
    tshift, tw, th = rom.data[to2], rom.data[to2 + 2], rom.data[to2 + 3]
    ba = beh_addr - 0x08000000
    beh = (ba, rom.u16(ba), rom.u16(ba + 4), rom.u16(ba + 6))
    cm0 = cms[0] - 0x08000000
    W, H = rom.data[cm0 + 2] * 240, rom.data[cm0 + 3] * 160
    null_mid = rom.u16(chunks_addr + rom.data[cm0 + 1] * 300)
    draw_set = set(gen) - set(para)
    if name in STAGE_TILEMAP_RENDER:
        draw_set = set(gen) | {0}
    gs = [_stage_gfx(rom, a) for a in addrs]
    for g in gs:
        if g is None:
            continue
        if pals and g.get('pal'):
            pal = list(g['pal'])
            d0 = g.get('dst', 0)
            for p, fi in pals:
                lo = p['start_raw']
                for k, c in enumerate(p['colors'][fi]):
                    j = lo + k - d0 * 16
                    if 0 <= j < len(pal):
                        pal[j] = _u16_rgba(c)
            g['pal'] = pal
        g['nib'] = _nibble_tiles(g) if g.get('bpp', 4) == 4 and len(g['tiles']) >= 32 else None
    cb = None
    if clip:
        cx0 = max(0, min(clip[0], rom.data[cm0 + 2]))
        cy0 = max(0, min(clip[1], rom.data[cm0 + 3]))
        cx1 = max(cx0 + 1, min(clip[2], rom.data[cm0 + 2]))
        cy1 = max(cy0 + 1, min(clip[3], rom.data[cm0 + 3]))
        cb = (cx0 * 240, cy0 * 160, cx1 * 240, cy1 * 160)
        vclip = (cx0, cy0, cx1, cy1)
    else:
        vclip = None
    is_tm = name in STAGE_TILEMAP_RENDER
    use_clip = bool(cb) and not is_tm
    clip_arg = vclip if use_clip else None
    if layer > 0:
        return _stage_layer_image(rom, tiles_addr, chunks_addr, nmeta, gs, to2, tshift, tw, th,
                                  cms[layer], False, null_mid, {}, {},
                                  beh=beh, layer_idx=layer,
                                  draw_set=draw_set if is_tm else (set(gen) & set(para)),
                                  strict_fit=False, clip=clip_arg,
                                  pair_fix=STAGE_LAYER_PAIR_FIX.get(name, {}).get(layer))
    if use_clip:
        outw, outh = cb[2] - cb[0], cb[3] - cb[1]
    else:
        outw, outh = W, H
    layers = []
    if is_tm:
        im = _stage_terrain_tilemap(rom, tiles_addr, chunks_addr, nmeta, gs, to2, tshift, tw, th,
                                    cms[0], null_mid, STAGE_INIT_SHIFTS.get(name, []),
                                    STAGE_TILEMAP_PAIR_FIX.get(name))
        if im is not None:
            layers.append((prios[0], 0, im))
        # STAGE_SPLIT_LAYERS（missile_factory）：layer1/2 另出 stage_bg 分块，不进关卡全图
        li_iter = [] if name in STAGE_SPLIT_LAYERS else [(1, cms[1]), (2, cms[2])]
    else:
        li_iter = list(enumerate(cms))
    for li, cm in li_iter:
        im = _stage_layer_image(rom, tiles_addr, chunks_addr, nmeta, gs, to2, tshift, tw, th,
                                cm, li == 0, null_mid, {}, {},
                                beh=beh, layer_idx=li, draw_set=draw_set, strict_fit=False,
                                clip=clip_arg,
                                pair_fix=STAGE_LAYER_PAIR_FIX.get(name, {}).get(li))
        if im is None:
            continue
        if im.size[0] > outw or im.size[1] > outh:
            im = im.crop((0, 0, min(im.size[0], outw), min(im.size[1], outh)))
        layers.append((prios[li], li, im))
    layers.sort(key=lambda t: (t[0], t[1]), reverse=True)
    out = Image.new('RGBA', (outw, outh), (0, 0, 0, 0))
    for _, _, im in layers:
        out.alpha_composite(im, (0, 0))
    if cb and not use_clip:
        out = out.crop(cb)
    return out


def export_sunken_pillar_lamp(rom, anim_dir, log=print):
    """柱子灯单独抠出：16×40，PANIM_148 亮/暗 2 帧 → stage_anim/sunken_library_pillar_lamp/frame_00..01.png"""
    p148 = panim_load(rom, 148)
    if not p148:
        return 0
    d = os.path.join(anim_dir, 'sunken_library_pillar_lamp')
    os.makedirs(d, exist_ok=True)
    made = 0
    for i in (0, 1):
        im = _stage_map_layer_with_pal(rom, 'sunken_library', 0, [(p148, i)])
        im.crop(SUNKEN_PILLAR_LAMP_BOX).save(os.path.join(d, 'frame_%02d.png' % i))
        made += 1
    log('  sunken pillar lamp: %d' % made)
    return made


# ---- 关卡图上的调色板动画（PANIM 改 tileset 调色板 → 关卡某块画面循环变色） ----
# 全关卡排查方式：对每个 stage 实际用到的 (tileset, bank)，把 ROM 里静态调色板与该 tileset/bank
# 用到的颜色，和全部 279 条 PANIM（palanim.ts：起始色索引 + 帧颜色 + 脚本）逐色精确比对：
#   * 整 bank 多色命中（≥ 3 色、几乎全等）且只有一个 stage 图块集能对上的 → 属于该 stage 的调色板动画；
#   * 命中颜色落在关卡图实际绘制的 chunk 格（layer0 地形 / layer1·2 里 nibble ∈ draw_set 的格子）的 → 会动；
#   * 只在 gen∩para（视差层）格子里 → 用层号 1/2 渲染该视差层再裁。
# 按格子 8 邻域分成连通块（间隔 ≤ 2 格合并），一块一个文件夹（多块时加 _1.._n 后缀），
# 每帧按 PANIM 帧号顺序输出（同 PAL_BG_ANIMS 的做法，不带脚本时长）。
# 例：spacecraft 最右上角两间机房 = PANIM_007（snow ts4 bank10 色 2..15，14 色 9 帧，青蓝辉光脉冲）
#     + PANIM_010（bank 9 色 14 最亮青色高光，1 色 6 帧，闪烁）；红色六边形能量场 PANIM_008（ts3 bank 7 占位色）。
#     两条动画在游戏里同时各自循环，这里按 PANIM 各出一组帧。
STAGE_MAP_PAL_ANIMS = [
    # 每项：(文件夹名, stage, 裁切格 (x0, y0, x1, y1)（1 格 = 240×160）, PANIM 号, 层号（0 = 关卡全图，1/2 = 视差层））
    # 来源：扫描每个 stage 实际用到的 tileset/bank 调色板，与全部 279 条 PANIM 逐色精确比对（整 bank 多色匹配）
    ('spacecraft_engine_rooms_glow', 'spacecraft', (16, 1, 18, 2), 7, 0),
    ('spacecraft_engine_rooms_core', 'spacecraft', (16, 1, 18, 2), 10, 0),
    ('spacecraft_energy_field', 'spacecraft', (15, 1, 16, 2), 8, 0),
    ('repair_factory_red_lights_glow_2', 'repair_factory', (21, 1, 24, 5), 45, 0),
    # repair_factory 三处占位色调色板（PANIM_044/045/048 连续编号，正好各自覆盖一段纯色占位）：
    #   044 = ts0 bank6 色12..15（墙面/机台小光点，12 帧青蓝脉冲，实测 452 px）；045 = ts1 bank11 色10..15（光点，20 帧红色脉冲，11372 px）；
    #   048 = ts4 bank13 色3..7（只在 layer2 视差层的红条，16 帧，691 px）
    ('repair_factory_blue_lights_glow_1', 'repair_factory', (1, 1, 2, 2), 44, 0),
    ('repair_factory_blue_lights_glow_2', 'repair_factory', (18, 1, 21, 3), 44, 0),
    ('repair_factory_blue_lights_glow_3', 'repair_factory', (23, 1, 24, 3), 44, 0),
    ('repair_factory_red_lights_glow_1', 'repair_factory', (16, 2, 19, 6), 45, 0),
    ('repair_factory_red_lights_glow_3', 'repair_factory', (29, 5, 31, 6), 45, 0),
    ('repair_factory_bg_red_bars_glow_1', 'repair_factory', (18, 2, 19, 5), 48, 2),
    ('repair_factory_bg_red_bars_glow_2', 'repair_factory', (29, 5, 31, 6), 48, 2),
    ('anatre_forest_pal264', 'anatre_forest', (8, 2, 11, 4), 264, 0),
    ('anatre_forest_ground_pal218', 'anatre_forest', (1, 3, 9, 4), 218, 0),
    ('anatre_forest_bg_pal227', 'anatre_forest', (31, 1, 33, 3), 227, 1),
    ('anatre_forest_shadow_pal221', 'anatre_forest', (1, 2, 10, 4), 221, 0),
    ('anatre_forest_bg_pal228', 'anatre_forest', (31, 2, 32, 3), 228, 2),
    ('area_x2_wall_pal143_1', 'area_x2', (11, 16, 13, 17), 143, 0),
    ('area_x2_wall_pal143_2', 'area_x2', (16, 13, 17, 14), 143, 0),
    ('area_x2_wall_pal143_3', 'area_x2', (17, 6, 18, 9), 143, 0),
    ('area_x2_wall_pal144_1', 'area_x2', (11, 16, 13, 17), 144, 0),
    ('area_x2_wall_pal144_2', 'area_x2', (16, 13, 17, 14), 144, 0),
    ('area_x2_wall_pal144_3', 'area_x2', (17, 6, 18, 9), 144, 0),
    ('energy_facility_pal264_1', 'energy_facility', (26, 1, 33, 2), 264, 0),
    ('energy_facility_pal264_2', 'energy_facility', (41, 1, 44, 3), 264, 0),
    ('energy_facility_reactor_pal195_1', 'energy_facility', (4, 4, 6, 5), 195, 0),
    ('giant_elevator_bg_pal216_1', 'giant_elevator', (12, 5, 13, 6), 216, 2),
    ('giant_elevator_bg_pal216_2', 'giant_elevator', (12, 10, 13, 11), 216, 2),
    ('giant_elevator_bg_pal216_3', 'giant_elevator', (19, 13, 20, 16), 216, 2),
    ('ice_base_chamber_pal137', 'ice_base', (25, 1, 37, 6), 137, 0),
    ('ice_base_lamp_pal140', 'ice_base', (35, 1, 37, 3), 140, 0),
    ('ice_base_bg_pal138', 'ice_base', (27, 3, 34, 6), 138, 2),
    ('missile_factory_hall_machine_glow_1', 'missile_factory', (18, 10, 19, 12), 209, 0),
    ('missile_factory_hall_machine_glow_2', 'missile_factory', (21, 10, 22, 12), 209, 0),
    ('missile_factory_hall_machine_glow_3', 'missile_factory', (24, 10, 25, 12), 209, 0),
    ('missile_factory_console_glow', 'missile_factory', (1, 12, 3, 13), 211, 0),
    ('missile_factory_console_readout', 'missile_factory', (1, 12, 3, 13), 212, 0),
    ('ocean_east_shaft_glow_b_1', 'ocean', (47, 3, 48, 5), 239, 0),
    ('ocean_east_shaft_glow_b_2', 'ocean', (47, 8, 48, 10), 239, 0),
    ('ocean_east_shaft_glow_a_1', 'ocean', (47, 3, 48, 5), 238, 0),
    ('ocean_east_shaft_glow_a_2', 'ocean', (47, 8, 48, 10), 238, 0),
    ('resistance_base_panel_pal108_1', 'resistance_base', (1, 2, 2, 3), 108, 0),
    ('resistance_base_panel_pal108_2', 'resistance_base', (14, 1, 15, 2), 108, 0),
    ('resistance_base_panel_pal110_1', 'resistance_base', (1, 2, 2, 3), 110, 0),
    ('resistance_base_panel_pal110_2', 'resistance_base', (14, 1, 15, 2), 110, 0),
    ('resistance_base_panel_pal111_1', 'resistance_base', (1, 2, 2, 3), 111, 0),
    ('resistance_base_panel_pal111_2', 'resistance_base', (14, 1, 15, 2), 111, 0),
    ('resistance_base_panel_pal109_1', 'resistance_base', (1, 2, 2, 3), 109, 0),
    ('resistance_base_panel_pal109_2', 'resistance_base', (14, 1, 15, 2), 109, 0),
    ('resistance_base_panel_pal112_1', 'resistance_base', (1, 2, 2, 3), 112, 0),
    ('resistance_base_panel_pal112_2', 'resistance_base', (14, 1, 15, 2), 112, 0),
    ('spacecraft_east_shaft_glow', 'spacecraft', (14, 2, 17, 8), 9, 0),
    ('spacecraft_snow_crystals_glow', 'spacecraft', (5, 8, 13, 11), 5, 0),
    ('sub_arcadia_scrap_glow', 'sub_arcadia', (1, 1, 6, 11), 166, 0),
    ('sub_arcadia_bg_pal127', 'sub_arcadia', (2, 6, 5, 11), 127, 0),
    ('sunken_library_purple_pal149_1', 'sunken_library', (1, 2, 5, 4), 149, 0),
    ('sunken_library_purple_pal149_2', 'sunken_library', (9, 3, 17, 4), 149, 0),
    ('sunken_library_purple_pal149_3', 'sunken_library', (20, 1, 21, 4), 149, 0),
    ('sunken_library_pal269_1', 'sunken_library', (13, 6, 17, 8), 269, 0),
    ('sunken_library_pal269_2', 'sunken_library', (19, 6, 24, 8), 269, 0),
    ('sunken_library_pal269_3', 'sunken_library', (23, 2, 25, 3), 269, 0),
    ('sunken_library_pal269_4', 'sunken_library', (27, 4, 31, 6), 269, 0),
    ('sunken_library_lamp_pal153', 'sunken_library', (24, 2, 27, 3), 153, 0),
    ('twilight_desert_rock_mound_glow', 'twilight_desert', (18, 3, 19, 4), 132, 0),
    ('volcano_lava_pit_glow_a_1', 'volcano', (26, 2, 30, 3), 53, 0),
    ('volcano_lava_pit_glow_a_2', 'volcano', (33, 4, 34, 5), 53, 0),
    ('volcano_lava_pit_glow_a_3', 'volcano', (40, 2, 45, 3), 53, 0),
    ('volcano_lava_pit_glow_b_1', 'volcano', (26, 2, 30, 3), 54, 0),
    ('volcano_lava_pit_glow_b_2', 'volcano', (33, 4, 34, 5), 54, 0),
    ('volcano_lava_pit_glow_b_3', 'volcano', (40, 2, 45, 3), 54, 0),
    ('volcano_lava_floor_glow_1', 'volcano', (10, 3, 11, 4), 50, 0),
    ('volcano_lava_floor_glow_2', 'volcano', (13, 3, 22, 4), 50, 0),
    ('volcano_lava_floor_glow_3', 'volcano', (26, 3, 30, 4), 50, 0),
    ('volcano_lava_river_glow', 'volcano', (20, 3, 23, 4), 51, 0),
    ('volcano_bg_lava_glow_a_1', 'volcano', (26, 2, 29, 4), 56, 2),
    ('volcano_bg_lava_glow_a_2', 'volcano', (40, 2, 43, 4), 56, 2),
    ('volcano_bg_lava_glow_b_1', 'volcano', (26, 2, 29, 4), 57, 2),
    ('volcano_bg_lava_glow_b_2', 'volcano', (40, 2, 43, 4), 57, 2),
    ('weil_labo_pal259_1', 'weil_labo', (1, 1, 18, 5), 259, 0),
    ('weil_labo_pal259_2', 'weil_labo', (22, 1, 26, 4), 259, 0),
    ('weil_labo_pal259_3', 'weil_labo', (28, 4, 31, 9), 259, 0),
    ('weil_labo_pal260_1', 'weil_labo', (1, 1, 15, 5), 260, 0),
    ('weil_labo_pal260_2', 'weil_labo', (22, 1, 26, 4), 260, 0),
    ('weil_labo_pal260_3', 'weil_labo', (28, 7, 31, 9), 260, 0),
    ('weil_labo_pal262_1', 'weil_labo', (1, 1, 11, 4), 262, 0),
    ('weil_labo_pal262_2', 'weil_labo', (14, 1, 23, 5), 262, 0),
    ('weil_labo_pal262_3', 'weil_labo', (25, 2, 29, 3), 262, 0),
    ('weil_labo_pal262_4', 'weil_labo', (28, 6, 30, 9), 262, 0),
    ('weil_labo_pal263_1', 'weil_labo', (1, 2, 14, 9), 263, 0),
    ('weil_labo_pal263_2', 'weil_labo', (23, 1, 25, 4), 263, 0),
    ('weil_labo_pal264_1', 'weil_labo', (10, 2, 15, 5), 264, 0),
    ('weil_labo_pal264_2', 'weil_labo', (22, 1, 26, 4), 264, 0),
    ('weil_labo_pal261', 'weil_labo', (25, 2, 30, 9), 261, 0),
]

# 关卡静态图里“用了调色板动画的调色板”的区块：静态图按该 PANIM 的第 0 帧（游戏起始帧）上色。
#   spacecraft：ts3 bank 7 色 5..12 是占位色 → 不修正的话红色能量场会出现青/黄/绿/品红杂点
STAGE_MAP_STATIC_PANIM = {
    'spacecraft': [8],
    'repair_factory': [44, 45],
}


STAGE_MAP_PAL_ANIM_PAD = 2     # 对象裁剪时四周留的透明像素


def _pal_object_mask(rom, sname, layer, box, pid):
    """该调色板动画的“对象”蒙版：把该 PANIM 涉及到的调色板 bank（raw 索引所在的 bank）整段染成品红，
    渲染一遍关卡图，品红像素 = 用到这些 bank 的图块像素（= 这个动画所作用的对象本体，含不动的静态部分）。
    这样不用自己扫描 chunk map，tilemap shift / 多层 / 视差层都由渲染管线处理。"""
    p = panim_load(rom, pid)
    if not p:
        return None
    b0 = p['start_raw'] // 16
    b1 = p['end_raw'] // 16
    fake = {'start_raw': b0 * 16, 'colors': [[0x7C1F] * (16 * (b1 - b0 + 1))]}
    im = _stage_map_layer_with_pal(rom, sname, layer, [(fake, 0)], clip=box)
    if im is None:
        return None
    a = np.array(im)
    return (a[:, :, 0] == 255) & (a[:, :, 1] == 0) & (a[:, :, 2] == 255) & (a[:, :, 3] > 0)


def export_stage_map_pal_anims(rom, anim_dir, log=print):
    """关卡图/视差层上的调色板动画（见 STAGE_MAP_PAL_ANIMS）逐帧输出到 stage_anim/<名>/frame_XX.png。
    每帧 = 裁到“对象本体”（用到被动画 bank 的图块像素）、其余透明的单独素材。"""
    made = 0
    for name, sname, box, pid, layer in STAGE_MAP_PAL_ANIMS:
        p = panim_load(rom, pid)
        if not p or not p.get('colors'):
            continue
        frames = []
        for fi in range(len(p['colors'])):
            im = _stage_map_layer_with_pal(rom, sname, layer, [(p, fi)], clip=box)
            if im is None:
                frames = []
                break
            frames.append(im)
        if not frames:
            continue
        a0 = np.array(frames[0])
        mask = np.zeros(a0.shape[:2], dtype=bool)
        for f in frames[1:]:
            mask |= (np.array(f) != a0).any(2)
        if not mask.any():
            log('  skip (no visible change): %s' % name)
            continue
        om = _pal_object_mask(rom, sname, layer, box, pid)
        if om is None or not om.shape == mask.shape:
            om = mask
        else:
            # 对象蒙版必须盖住所有会变的像素，否则取并集
            om = om | mask
        ys, xs = np.nonzero(om)
        hh, ww = a0.shape[:2]
        pad = STAGE_MAP_PAL_ANIM_PAD
        bx0 = max(0, int(xs.min()) - pad)
        by0 = max(0, int(ys.min()) - pad)
        bx1 = min(ww, int(xs.max()) + 1 + pad)
        by1 = min(hh, int(ys.max()) + 1 + pad)
        d = os.path.join(anim_dir, name)
        os.makedirs(d, exist_ok=True)
        for fi, f in enumerate(frames):
            arr = np.array(f)
            arr[~om] = 0
            Image.fromarray(arr, 'RGBA').crop((bx0, by0, bx1, by1)).save(os.path.join(d, 'frame_%02d.png' % fi))
            made += 1
    log('  stage map palette anims: %d' % made)
    return made


def export_stage_bg(rom, out_dir, log=print):
    """舞台背景层（43~98 / 106~108）。每张是 32×32 或小块的 tilemap，
    游戏里按 layer/相机拼到 512×256 的 BG 上并滚动/循环。
    另外输出上下拼接成 256×512 一屏的组合（BG_STACK）。"""
    os.makedirs(out_dir, exist_ok=True)
    made = 0
    imgs = {}
    for k in sorted(STAGE_BG_STAGE):
        if k in BG_SKIP:
            continue
        try:
            img = compose_stage_map(rom, k, STAGE_BG_STAGE[k])
        except Exception:
            img = None
        if img is None:
            continue
        if k in STAGE_BG_ALPHA:
            a = img.getchannel('A').point(lambda v: int(round(v * STAGE_BG_ALPHA[k])))
            img.putalpha(a)
        name = STAGE_BG_NAMES.get(k, 'BG_%d' % k)
        img.save(os.path.join(out_dir, '%03d_%s.png' % (k, name)))
        imgs[k] = img
        made += 1
    # 上下拼屏
    for a, b in BG_STACK_V:
        ia, ib = imgs.get(a), imgs.get(b)
        if ia is None or ib is None:
            continue
        w = max(ia.width, ib.width)
        st = Image.new('RGBA', (w, ia.height + ib.height), (0, 0, 0, 0))
        st.paste(ia, (0, 0))
        st.paste(ib, (0, ia.height))
        na = STAGE_BG_NAMES.get(a, 'BG_%d' % a)
        nb = STAGE_BG_NAMES.get(b, 'BG_%d' % b)
        st.save(os.path.join(out_dir, '%03d_%s+%03d_%s_stack.png' % (a, na, b, nb)))
        made += 1
    # 左右拼屏
    for a, b in BG_STACK_H:
        ia, ib = imgs.get(a), imgs.get(b)
        if ia is None or ib is None:
            continue
        h = max(ia.height, ib.height)
        st = Image.new('RGBA', (ia.width + ib.width, h), (0, 0, 0, 0))
        st.paste(ia, (0, 0))
        st.paste(ib, (ia.width, 0))
        na = STAGE_BG_NAMES.get(a, 'BG_%d' % a)
        nb = STAGE_BG_NAMES.get(b, 'BG_%d' % b)
        st.save(os.path.join(out_dir, '%03d_%s+%03d_%s_stackLR.png' % (a, na, b, nb)))
        made += 1
    log('  stage bg: %d' % made)
    return made


def _object_gfx_set(rom, idx):
    """object 的纹理集。多数 object 只有 1 张图；元精灵的 sheet 字段超出时，
    按图形池的下一项取（018/029/030 就是这种），若下一项放不下这帧要的 tile，
    则回退到本 object 自己的图（026/027 属性特效就是这样）。"""
    base = OBJECT_TABLE + idx * 20
    g0 = rom._gfx_entry(base)
    if g0 is None:
        return []

    def with_pal(p, g):
        pal = palette_of_entry(rom, OBJECT_TABLE, (p - OBJECT_TABLE) // 20, stride=20, limit=254)
        if not pal:
            # NO_PAL 且没有任何图形往这个 bank 写过调色板：游戏里这格保持黑色（未载入）
            # 例如 061 Object61 = 黑い円，图形只用 1 号色
            vals = set()
            for b in g['tiles']:
                vals.add(b & 0xF)
                vals.add(b >> 4)
            vals.discard(0)
            if len(vals) <= 2:
                pal = [(0, 0, 0, 0)] + [(0, 0, 0, 255)] * 15
        if pal:
            g['pal'] = pal
        return g

    with_pal(base, g0)
    try:
        metas = rom.metasprites(idx, OBJ_META_TABLE)
    except Exception:
        metas = []
    n0 = len(g0['tiles']) // (64 if g0['bpp'] == 8 else 32)
    need = {}
    for mm in metas:
        mx = 0
        for (a, x, y) in mm['subs']:
            t0 = a & 0x3FF
            tw, th = SIZES[(a >> 14) & 3][(a >> 12) & 3]
            # 单块占位帧：直接指向图块表后 1 格的空白块（tile==n0，x=y=0），
            # 游戏里用来当「不显示」占位（如 139 能量设施按钮的 metas 30/31/34）
            if t0 == n0 and len(mm['subs']) == 1 and x == 0 and y == 0:
                continue
            mx = max(mx, t0 + tw * th)
        need[mm['sheet']] = max(need.get(mm['sheet'], 0), mx)
    out = [g0]
    if n0 < need.get(0, 0):
        # 自身的图放不下这些帧（如 030 LemminglesNest 共用 Lemmingles 的图）
        # 在图形池里找“能装下且最近”的一项
        best = None
        for e in range(254):
            if e == idx:
                continue
            p = OBJECT_TABLE + e * 20
            g = rom._gfx_entry(p)
            if g is None:
                continue
            ne = len(g['tiles']) // (64 if g['bpp'] == 8 else 32)
            if ne < need.get(0, 0):
                continue
            d = abs(e - idx)
            if best is None or d < best[0]:
                best = (d, e, p, g)
        if best is not None:
            g0 = with_pal(best[2], best[3])
            out[0] = g0
            n0 = len(g0['tiles']) // (64 if g0['bpp'] == 8 else 32)
    for s in range(1, max(need) + 1 if need else 1):
        p = base + s * 20
        g = rom._gfx_entry(p)
        n = len(g['tiles']) // (64 if g['bpp'] == 8 else 32) if g else 0
        if g is not None and n >= need.get(s, 0):
            out.append(with_pal(p, g))
        elif n0 >= need.get(s, 0):
            out.append(g0)
        elif g is not None:
            out.append(with_pal(p, g))
        else:
            out.append(g0)
    return out


def _export_efacility_btn_139(rom, sdir, default_pal):
    """139 EnergyFacilityBtn（src/enemy/reactor_core_switch.c）：
      anim 号 = dir + state*24（dir=0..23 绕反应堆核的朝向）；
      state 0 完整 / 1 受损 用 palID 0 → OBJ bank 4，reactor_core.c 的 PANIM_203 把它做成 4 帧红色脉冲；
      state 2 打坏 用 palID 1 → bank 5，PANIM_204 写死为原始调色板；
      占位空帧（state0/1 的 dir11..13，state2 的 dir10..14）跳过。
    输出 state0_intact/pal203_f0..f3/dirNN.png、state1_damaged/pal203_f0..f3/dirNN.png、state2_broken/dirNN.png。"""
    gfx = _object_gfx_set(rom, 139)
    metas = rom.metasprites(139, OBJ_META_TABLE)
    anims = rom.animations(139, OBJ_ANIM_TABLE)
    base_pal = gfx[0].get('pal')
    p203 = panim_load(rom, 203)
    p204 = panim_load(rom, 204)

    def pal_with(pi, fi):
        p = list(base_pal)
        for k, c in enumerate(pi['colors'][fi]):
            i = pi['start'] + k
            if 0 <= i < len(p):
                p[i] = _u16_rgba(c)
        return p

    pulse = [pal_with(p203, i) for i in range(len(p203['colors']))] if p203 else []
    broken = pal_with(p204, 0) if p204 else base_pal
    defs = [
        ('state0_intact', 0, [('pal203_f%d' % i, p) for i, p in enumerate(pulse)] or [('', base_pal)]),
        ('state1_damaged', 1, [('pal203_f%d' % i, p) for i, p in enumerate(pulse)] or [('', base_pal)]),
        ('state2_broken', 2, [('', broken)]),
    ]
    made = 0
    for sname, st, plist in defs:
        for pname, pal in plist:
            pdir = os.path.join(sdir, sname, pname) if pname else os.path.join(sdir, sname)
            os.makedirs(pdir, exist_ok=True)
            for d in range(24):
                ai = st * 24 + d
                if ai >= len(anims) or not anims[ai]:
                    continue
                midx = anims[ai][0][0]
                if midx >= len(metas):
                    continue
                img = render_frame(metas[midx], gfx, default_pal, pal)
                if img is None or img.getchannel('A').getbbox() is None:
                    continue        # 占位空帧（游戏里该 dir 不显示）
                img.save(os.path.join(pdir, 'dir%02d.png' % d))
                made += 1
    return made


def export_object_sets(rom, out_dir, default_pal, do_sheets=False, log=print, limit=254):
    os.makedirs(out_dir, exist_ok=True)
    made_sets = 0
    made_frames = 0
    for idx in range(limit):
        p = OBJECT_TABLE + idx * 20
        if p + 20 > rom.n:
            break
        size = rom.u32(p + 4) & 0x3FFFFF
        if size == 0:
            continue
        gfx = _object_gfx_set(rom, idx)
        if not gfx:
            continue
        try:
            metas = rom.metasprites(idx, OBJ_META_TABLE)
            anims = rom.animations(idx, OBJ_ANIM_TABLE)
        except Exception:
            continue
        if not metas or not anims:
            continue
        # 多 bank 且每个元精灵占一块 64 格的（205/206/208 任务头像）：
        # 代码里 p->palID = work[1]，即第 i 个头像用第 i 个 bank
        meta_bank = {}
        pal0 = gfx[0].get('pal')
        if pal0 and len(pal0) >= 32 and len(metas) == len(pal0) // 16:
            okp = True
            for i, mm0 in enumerate(metas):
                tt = [a & 0x3FF for a, x, y in mm0['subs']]
                if (min(tt) if tt else -1) != i * 64:
                    okp = False
                    break
            if okp:
                meta_bank = {i: i for i in range(len(metas))}
        name = LABELS_OBJECT.get('%03d' % idx, 'obj_%d' % idx)
        leaf = '%03d_%s' % (idx, safe_name(name))
        grp = OBJECT_GROUP.get(idx)
        top = OBJECT_TOP.get(grp.split('/')[0], 'objects') if grp else 'objects'
        # 不再保留分组中间层：直接 顶层类目/<编号_名字>（如 enemies/006_EnemyBatring、menu/014_MenuChipIcon）
        sdir = os.path.join(out_dir, top, leaf)
        if idx == 139:
            made = _export_efacility_btn_139(rom, sdir, default_pal)
            if made:
                made_sets += 1
                made_frames += made
            continue
        if idx in OBJECT_PANIM_TIMELINE:
            made = 0
            amap = OBJECT_PANIM_TIMELINE[idx]
            for ai, frames in enumerate(anims):
                if not frames:
                    continue
                plist = object_anim_panim_palettes(rom, amap.get(ai), pal0, frames)
                for k, fp in enumerate(plist):
                    adir = os.path.join(sdir, 'anim%d' % ai, 'pal%02d' % k)
                    os.makedirs(adir, exist_ok=True)
                    for fi, (midx, dur) in enumerate(frames):
                        if midx >= len(metas):
                            continue
                        mm = metas[midx]
                        if mm['sheet'] >= len(gfx):
                            mm = dict(mm, sheet=0)
                        img = render_frame(mm, gfx, default_pal, fp)
                        if img is None:
                            continue
                        img.save(os.path.join(adir, 'frame_%02d_d%d.png' % (fi, dur)))
                        made += 1
            if made:
                made_sets += 1
                made_frames += made
            continue
        states = object_panim_states(rom, idx, pal0)
        variants = []
        if states:
            variants = [('pal%02d' % i, p) for i, p in enumerate(states)]
        if not variants:
            variants = [(None, None)]
        made = 0
        for sub, spal in variants:
            vdir = sdir if sub is None else os.path.join(sdir, sub)
            for ai, frames in enumerate(anims):
                if not frames:
                    continue
                adir = vdir if len(anims) == 1 else os.path.join(vdir, 'anim%d' % ai)
                os.makedirs(adir, exist_ok=True)
                for fi, (midx, dur) in enumerate(frames):
                    if midx >= len(metas):
                        continue
                    mm = metas[midx]
                    if mm['sheet'] >= len(gfx):
                        mm = dict(mm, sheet=0)
                    fp = spal
                    if idx in OBJECT_ANIM_BANK and pal0:
                        dflt, ov = OBJECT_ANIM_BANK[idx]
                        b = ov.get(ai, dflt)
                        fp = pal0[b * 16:(b + 1) * 16] or fp
                    if midx in meta_bank:
                        bp = gfx[mm['sheet']].get('pal') if mm['sheet'] < len(gfx) else None
                        if bp:
                            k = meta_bank[midx]
                            fp = bp[k * 16:(k + 1) * 16] or fp
                    img = render_frame(mm, gfx, default_pal, fp)
                    if img is None:
                        continue
                    img.save(os.path.join(adir, 'frame_%02d_d%d.png' % (fi, dur)))
                    made += 1
        if made:
            made_sets += 1
            made_frames += made

    log('  object_frames: %d sets / %d frames' % (made_sets, made_frames))
    return made_sets, made_frames


# Omega ZX（omega_zx.c）的弹幕图形：调色板动画在攻击开始时就覆盖了所在 OBJ bank，
# 不能只导静态调色板：要把精灵动画和 PANIM 的计时器一起模拟，才是游戏里的逐帧顺序。
#   184 exceed_buster -> PANIM_167 @0x2C0 (OBJ bank 6)
#   185 binding_ball  -> PANIM_170 @0x2C0 (OBJ bank 6)，球出现前 Mode5 已经 Step 了 30 帧
#   186 spark_chaser  -> PANIM_168 @0x2E0 (OBJ bank 7)
#   187 triple_laser  -> PANIM_169 @0x300 (OBJ bank 8)
# 值 = (PANIM id, 精灵出现时调色板已经走过的帧数)
CHARA_PANIM = {184: (167, 0), 185: (170, 30), 186: (168, 0), 187: (169, 0)}


def _meta_bbox(m):
    xs = [x for a, x, y in m['subs']]
    ys = [y for a, x, y in m['subs']]
    xe = [x + SIZES[(a >> 14) & 3][(a >> 12) & 3][0] * 8 for a, x, y in m['subs']]
    ye = [y + SIZES[(a >> 14) & 3][(a >> 12) & 3][1] * 8 for a, x, y in m['subs']]
    return min(xs), min(ys), max(xe), max(ye)


def _panim_states_timeline(seq, count):
    """按 Anim_Play/Anim_Update 的时长规则，返回每个 tick 的调色板帧号。
    seq = [(帧号, 时长), ...]（时长是 AnimCmd.frame，首帧实际为 frame+1）"""
    out = []
    cmd = 0
    dur = seq[0][1] + 1
    while len(out) < count:
        out.append(seq[cmd][0])
        dur -= 1
        if dur == 0:
            cmd = (cmd + 1) % len(seq)
            dur = seq[cmd][1]
    return out


def export_panim_sequence(rom, gfx, anims, metas, default_pal, sdir, pid, phase, log=print):
    """把精灵动画和调色板动画按同一时间轴渲染：每个 tick 一帧，共用同一画布。
    输出 animN/frame_XX_palZZ.png（顺序 = 游戏播放顺序）。"""
    pi = panim_load(rom, pid)
    if not pi or not pi['colors'] or not pi['script']:
        return 0
    seq = pi['script']
    base = list(gfx[0].get('pal') or default_pal)

    def pal_for(state):
        p = list(base)
        for k, c in enumerate(pi['colors'][state]):
            if 0 <= k < len(p):
                p[k] = _u16_rgba(c)
        return p

    os.makedirs(sdir, exist_ok=True)
    made = 0
    for ai, frames in enumerate(anims):
        if not frames:
            continue
        ticks = []
        for i, (midx, dur) in enumerate(frames):
            d = dur + 1 if i == 0 else dur
            ticks += [midx] * max(1, d)
        boxes = [_meta_bbox(metas[m]) for m, _ in frames]
        x0 = min(b[0] for b in boxes)
        y0 = min(b[1] for b in boxes)
        W = max(b[2] for b in boxes) - x0
        H = max(b[3] for b in boxes) - y0
        tl = _panim_states_timeline(seq, phase + len(ticks) + 2)
        adir = os.path.join(sdir, 'anim%d' % ai)
        if os.path.isdir(adir):
            shutil.rmtree(adir, ignore_errors=True)
        os.makedirs(adir, exist_ok=True)
        for t, midx in enumerate(ticks):
            state = tl[phase + t]
            g_use = [dict(g, pal=pal_for(state)) for g in gfx]
            im = render_frame(metas[midx], g_use, default_pal)
            if im is None:
                continue
            bx0, by0, _, _ = _meta_bbox(metas[midx])
            canvas = Image.new('RGBA', (W, H), (0, 0, 0, 0))
            canvas.alpha_composite(im, (bx0 - x0, by0 - y0))
            canvas.save(os.path.join(adir, 'frame_%02d_pal%02d.png' % (t, state)))
            made += 1
    if made:
        log('  %s: %d frames (panim %d, phase %d)' % (os.path.basename(sdir), made, pid, phase))
    return made


def weapon_pal_variants(rom, idx, gfx):
    """根据反编译逻辑给出该 weapon 组要导出的配色变体 [(子目录名 or None, gfx)]。

    只保留像素真正用到的索引上有差异的配色，避免生成完全一样的重复目录。
    """
    used = set()
    for _g in gfx:
        for _b in _g['tiles']:
            used.add(_b & 0xF)
            used.add(_b >> 4)
    used.discard(0)
    out = []
    seen = set()
    for sub, (src, key) in weapon_variants(idx):
        if src == 'zero':
            gp = rom.palette_n(ZERO_PAL_BASE + key * 32, 32)
        else:
            gp = rom.palette_n(WEAPON_PAL_BASE + WEAPON_PAL_OFFSET[key], 32)
        sig = tuple(gp[i] for i in sorted(used))
        if sig in seen:
            continue
        seen.add(sig)
        out.append((sub, [dict(_g, pal=gp) for _g in gfx]))
    if len(out) == 1:
        return [(None, out[0][1])]
    return out


def safe_name(s):
    for ch in '\\/:*?"<>|':
        s = s.replace(ch, '_')
    return s


def export_all(rom_path, out_dir, do_sheets=False, do_blocks=False, do_tables=True, force_pal=None, weapon_inline=False, log=print, progress=None):
    rom = Rom(rom_path)
    ok, msg = rom.check()
    log(msg)
    if not ok:
        raise RuntimeError(msg)
    pal_off = rom.find_palette()
    default_pal = rom.palette(pal_off)
    log('palette @0x%06X' % pal_off)

    stem = os.path.splitext(os.path.basename(rom_path))[0]
    base = os.path.join(out_dir, stem)
    # 每次重新导出前清空同名输出目录，避免旧版本的残留文件（如改版前的 anim/pal 目录）
    if os.path.isdir(base):
        shutil.rmtree(base, ignore_errors=True)
    os.makedirs(base, exist_ok=True)
    index_lines = []
    seen = {}
    total_frames = 0
    total_sets = 0

    for idx in range(ENTRY_COUNT):
        name = NAMES[idx] if idx < len(NAMES) else 'unk_%d' % idx
        label = ('%02d_%s' % (idx, name)) if idx < 64 else ('%03d_%s' % (idx, name))
        if progress:
            progress(idx, ENTRY_COUNT, label)
        try:
            anims = rom.animations(idx)
            metas = rom.metasprites(idx)
            is_weapon = idx >= 64 and name.startswith('weapon')
            gfx = rom.graphics(idx, prefer_inline=(idx >= 64 and not is_weapon))
            omega_gfx = None
            if idx < 64:
                # 角色：默认 none 身体；Omega Zero（idx 63）用 omega 套
                chip = 8 if name == 'omega_zero' else 0
                zp = rom.palette_n(ZERO_PAL_BASE + chip * 32, 32)
                for _g in gfx:
                    _g['pal'] = zp
                if idx in OMEGA_ZERO_ZERO_MOTIONS:
                    zom = rom.palette_n(ZERO_PAL_BASE + 8 * 32, 32)
                    omega_gfx = [dict(_g, pal=zom) for _g in gfx]
        except Exception:
            continue
        if not anims or not metas or not gfx:
            continue
        # 跳过占位条目（动画==Zero 基础待机 且 metasprite==Zero 待机）
        if idx >= 64:
            if (rom.u32(ANIM_TBL + idx * 4) == 0x083B581C and
                    rom.u32(META_TBL + idx * 4) == rom.u32(META_TBL)):
                continue
        sig = (rom.u32(ANIM_TBL + idx * 4), rom.u32(META_TBL + idx * 4),
               GFX_TBL + idx * 4 + rom.u32(GFX_TBL + idx * 4))
        if sig in seen:
            index_lines.append('%s  = same as %s (skipped)' % (label, seen[sig]))
            continue
        seen[sig] = label
        grp = CHARA_GROUP.get(idx)
        ctop = grp.split('/')[0] if grp else None
        # 不再保留中间层（如 zero/air/04_zero_air）→ characters/zero/04_zero_air
        sdir = os.path.join(base, 'characters', ctop, safe_name(label)) if ctop else os.path.join(base, 'characters', safe_name(label))
        if idx in CHARA_PANIM:
            _pid, _phase = CHARA_PANIM[idx]
            made = export_panim_sequence(rom, gfx, anims, metas, default_pal, sdir, _pid, _phase, log=log)
            if made:
                total_frames += made
                total_sets += 1
            continue
        made = 0
        variants = 0
        if is_weapon:
            pal_variants = weapon_pal_variants(rom, idx, gfx)
        elif omega_gfx is not None:
            pal_variants = [(None, gfx), ('omega', omega_gfx)]
        else:
            pal_variants = [(None, gfx)]
        for elem, g_use in pal_variants:
            edir = sdir if elem is None else os.path.join(sdir, elem)
            for ai, frames in enumerate(anims):
                if not frames:
                    continue
                adir = edir if len(anims) == 1 else os.path.join(edir, 'anim%d' % ai)
                os.makedirs(adir, exist_ok=True)
                variants += 1
                for fi, (midx, dur) in enumerate(frames):
                    if midx >= len(metas):
                        continue
                    img = render_frame(metas[midx], g_use, default_pal, force_pal)
                    if img is None:
                        continue
                    img.save(os.path.join(adir, 'frame_%02d_d%d.png' % (fi, dur)))
                    made += 1
        if made:
            total_frames += made
            total_sets += 1
            index_lines.append('%-46s anims %2d%s  frames %4d' % (label, variants // len(pal_variants),
                                                              ' x%d套' % len(pal_variants) if len(pal_variants) > 1 else '', made))

    try:
        export_object_sets(rom, base, default_pal,
                           do_sheets=False, log=log)
    except Exception as _e:
        log('object frames failed: %s' % _e)

    if do_tables:
        try:
            log('exporting bg maps / msgbox / dialog ...')
            export_color_table(rom, DIALOG_TABLE, os.path.join(base, 'menu'),
                               default_pal, LABELS_DIALOG, log=log, prefix='dialog_')
            nmaps, covered = export_bg_maps(rom, os.path.join(base, 'menu'), log=log)
            export_bg_parts(rom, os.path.join(base, 'menu'), covered, default_pal, log=log)
            export_stage_bg(rom, os.path.join(base, 'maps', 'stage_bg'), log=log)
            export_stage_maps(rom, os.path.join(base, 'maps', 'stage_maps'), log=log,
                              bg_dir=os.path.join(base, 'maps', 'stage_bg'))
            export_stage_anims(rom, os.path.join(base, 'maps', 'stage_anim'), log=log)
            export_stage_parallax(rom, os.path.join(base, 'maps', 'stage_bg'),
                                  os.path.join(base, 'maps', 'stage_anim'), log=log)
            export_scroll_bg_anims(rom, os.path.join(base, 'maps', 'stage_anim'), log=log)
            export_pal_bg_anims(rom, os.path.join(base, 'maps', 'stage_anim'), log=log)
            export_sunken_pillar_lamp(rom, os.path.join(base, 'maps', 'stage_anim'), log=log)
            export_stage_map_pal_anims(rom, os.path.join(base, 'maps', 'stage_anim'), log=log)
            export_fonts(rom, os.path.join(base, 'menu', 'font'), log=log)
            export_zero3d(rom, os.path.join(base, 'menu', 'zero3d'), log=log)
            export_msgboxes(rom, os.path.join(base, 'menu'), default_pal,
                            LABELS_DIALOG, log=log)
            export_cyberelf_mugshots(rom, os.path.join(base, 'menu', 'cyberelf'), default_pal, log=log)
        except Exception as _e:
            log('table export failed: %s' % _e)

    log('done: %d sets / %d frames -> %s' % (total_sets, total_frames, base))
    return base, total_sets, total_frames


class App:
    BG = '#ffffff'
    FG = '#1f2328'
    SUB = '#6b7280'
    LINE = '#e5e7eb'
    SOFT = '#f4f5f7'

    def __init__(self, root):
        self.root = root
        root.title('RMZ3')
        root.configure(bg=self.BG)
        root.resizable(False, False)
        root.geometry('540x400')
        self._icon = None
        try:
            icon = os.path.join(RES_DIR, 'ico.png')
            if os.path.isfile(icon):
                self._icon = tk.PhotoImage(file=icon)
                root.iconphoto(True, self._icon)
        except Exception:
            pass

        st = ttk.Style()
        try:
            st.theme_use('clam')
        except Exception:
            pass
        st.configure('TFrame', background=self.BG)
        st.configure('TLabel', background=self.BG, foreground=self.FG)
        st.configure('Sub.TLabel', foreground=self.SUB)
        st.configure('Link.TLabel', foreground='#2563eb', font=('Segoe UI', 8, 'underline'))
        st.configure('Title.TLabel', font=('Segoe UI', 11, 'bold'))
        st.configure('TEntry', fieldbackground=self.BG, foreground=self.FG, bordercolor='#d1d5db',
                     lightcolor='#d1d5db', darkcolor='#d1d5db', padding=3)
        st.configure('TButton', background=self.SOFT, foreground=self.FG, bordercolor='#d1d5db',
                     lightcolor=self.SOFT, darkcolor=self.SOFT, padding=(8, 3))
        st.map('TButton', background=[('active', '#e8eaee')])
        st.configure('Primary.TButton', background='#111827', foreground='#ffffff', bordercolor='#111827',
                     lightcolor='#111827', darkcolor='#111827', padding=(16, 5), font=('Segoe UI', 9, 'bold'))
        st.map('Primary.TButton', background=[('active', '#374151')])
        st.configure('Horizontal.TProgressbar', troughcolor=self.SOFT, background='#111827',
                     bordercolor=self.SOFT, lightcolor='#111827', darkcolor='#111827', thickness=6)

        wrap = ttk.Frame(root, padding=(16, 12, 16, 12))
        wrap.pack(fill='both', expand=True)

        form = ttk.Frame(wrap)
        form.pack(fill='x')
        ttk.Label(form, text='ROM').grid(row=0, column=0, sticky='w', pady=3)
        self.rom_var = tk.StringVar()
        ttk.Entry(form, textvariable=self.rom_var).grid(row=0, column=1, sticky='ew', padx=8, pady=3)
        ttk.Button(form, text='Browse', width=8, command=self.pick_rom).grid(row=0, column=2, pady=3)
        ttk.Label(form, text='Output').grid(row=1, column=0, sticky='w', pady=3)
        self.out_var = tk.StringVar()
        ttk.Entry(form, textvariable=self.out_var).grid(row=1, column=1, sticky='ew', padx=8, pady=3)
        ttk.Button(form, text='Browse', width=8, command=self.pick_out).grid(row=1, column=2, pady=3)
        form.columnconfigure(1, weight=1)

        bar = ttk.Frame(wrap)
        bar.pack(fill='x', pady=(10, 6))
        self.btn = ttk.Button(bar, text='Dump', style='Primary.TButton', command=self.start)
        self.btn.pack(side='left')

        self.pb = ttk.Progressbar(wrap, mode='determinate', maximum=ENTRY_COUNT, style='Horizontal.TProgressbar')
        self.pb.pack(fill='x', pady=(4, 4))
        self.status = ttk.Label(wrap, text='Ready', style='Sub.TLabel')
        self.status.pack(anchor='w', pady=(0, 6))

        self.log = tk.Text(wrap, height=8, bg='#fbfbfc', fg=self.FG, relief='flat',
                           highlightthickness=1, highlightbackground=self.LINE, highlightcolor=self.LINE,
                           font=('Consolas', 8), padx=6, pady=4, insertbackground=self.FG, wrap='none')
        self.log.pack(fill='both', expand=True)

        foot = ttk.Frame(wrap)
        foot.pack(fill='x', pady=(8, 0))
        ttk.Label(foot, text='by Ruimusume', style='Sub.TLabel').pack(side='left')
        self.repo = ttk.Label(foot, text='https://github.com/Ruimusume/rmz3_sprites',
                              style='Link.TLabel', cursor='hand2')
        self.repo.pack(side='right')
        self.repo.bind('<Button-1>', self.open_repo)

    def open_repo(self, _=None):
        webbrowser.open('https://github.com/Ruimusume/rmz3_sprites')

    def pick_rom(self):
        p = filedialog.askopenfilename(title='Select GBA ROM',
                                       filetypes=[('GBA ROM', '*.gba'), ('All files', '*.*')])
        if p:
            self.rom_var.set(p)
            if not self.out_var.get():
                self.out_var.set(os.path.dirname(p))
            try:
                rom = Rom(p)
                ok, msg = rom.check()
                self.write(msg)
            except Exception as e:
                self.write('read failed: %s' % e)

    def pick_out(self):
        p = filedialog.askdirectory(title='Select output folder')
        if p:
            self.out_var.set(p)

    def write(self, s):
        self.log.insert('end', s + '\n')
        self.log.see('end')
        self.root.update_idletasks()

    def start(self):
        rom, out = self.rom_var.get().strip(), self.out_var.get().strip()
        if not os.path.isfile(rom):
            messagebox.showerror('RMZ3', 'Select a valid ROM first.')
            return
        if not out:
            messagebox.showerror('RMZ3', 'Select an output folder first.')
            return
        self.btn.configure(state='disabled')
        self.log.delete('1.0', 'end')
        self.status.configure(text='Dumping...')
        threading.Thread(target=self.worker, args=(rom, out), daemon=True).start()

    def worker(self, rom, out):
        try:
            def prog(i, total, name):
                self.pb['value'] = i
                self.status.configure(text='%d / %d   %s' % (i + 1, total, name))
            base, sets, frames = export_all(rom, out, True, True, True, None, True,
                                            log=self.write, progress=prog)
            self.pb['value'] = ENTRY_COUNT
            self.status.configure(text='Done: %d sets / %d frames  ->  %s' % (sets, frames, base))
            self.open_out(base)
        except Exception as e:
            self.write('error: %s' % e)
            self.write(traceback.format_exc())
            self.status.configure(text='Failed')
        finally:
            self.btn.configure(state='normal')

    def open_out(self, base):
        pass


if __name__ == '__main__':
    # 打包自检：设 RMZ3_EXPORT_TEST=<输出目录> 时不开窗口，直接跑一遍导出（验证 exe 内 numpy/PIL 可用）
    _tout = os.environ.get('RMZ3_EXPORT_TEST')
    if _tout:
        try:
            _rom = sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(_tout), 'JP.gba')
            export_all(_rom, _tout, False, False, False, None, False, log=lambda s: None)
        except Exception:
            sys.exit(1)
        sys.exit(0)
    root = tk.Tk()
    App(root)
    root.mainloop()
