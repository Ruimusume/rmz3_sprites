# -*- coding: utf-8 -*-
"""
RMZ3 Sprite Dumper
RMZ3 = RockMan Zero 3 (JP / US)

Dumps every sprite frame of RMZ3 as transparent-background PNGs:
200 chara entries (player / weapons / bosses / enemies / doors / effects),
object sprites, plus BG / dialog / object tile tables.
"""
import os
import shutil
import struct
import threading
import traceback
import webbrowser
import tkinter as tk
from tkinter import ttk, filedialog, messagebox

from PIL import Image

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
ZERO_CHIPS = ('none', 'light', 'absorber', 'thunder', 'flame', 'ice', 'proto', 'ultima', 'omega')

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
for _a, _b, _s in ((43, 46, 'waterside'), (47, 54, 'volcano'), (55, 55, 'ruin'),
                   (56, 57, 'waterside'), (58, 60, 'resistance_base'), (61, 62, 'desert'),
                   (63, 65, 'antarctic'), (66, 66, 'area_x2'), (67, 71, 'waterside'),
                   (72, 76, 'weil_labo'), (77, 78, 'snow'), (79, 80, 'plant'),
                   (81, 89, 'missile'), (90, 98, 'elevator'), (106, 108, 'forest')):
    for _k in range(_a, _b + 1):
        STAGE_BG_STAGE[_k] = _s

STAGE_BG_NAMES = {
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

LABELS_BG = {'000': 'gGraphic_Capcom', '001': 'gGraphic_Inti', '002': 'gGraphic_TitleScreen', '003': 'gGraphic_TitleZero', '004': 'gGraphic_TitleCiel', '010': 'gGraphic_HUD', '011': 'gGraphic_MissionStart', '012': 'gGraphic_MissionFailed', '017': 'gGraphic_Unk17', '018': 'gGraphic_LogoDemo', '021': 'gGraphic_ExSkillMenu', '022': 'gGraphic_MiscMenu', '023': 'gGraphic_ElfMenu', '024': 'gGraphic_Zero3D', '033': 'gGraphics_ElfCat', '039': 'gGraphic_Unk39', '040': 'gGraphics_CyberElfTab', '043': 'gGraphic_CodeName', '102': 'gGraphic_GameOverString', '113': 'gGraphic_CsOmegaShip', '128': 'gGraphic_MinigameCiel', '129': 'gGraphic_OpeningAnim0', '130': 'gGraphic_OpeningAnim1', '131': 'gGraphic_OpeningAnim2'}
LABELS_DIALOG = {'000': 'MsgBox0', '001': 'Dummy1', '002': 'MugshotZero', '003': 'MugshotBlazin', '004': 'MugshotChildre', '005': 'MugshotHellbat', '006': 'MugshotDeathtanz', '007': 'MugshotCubit', '008': 'MugshotGlacierle', '009': 'MugshotVolteel', '010': 'MugshotTretista', '011': 'MugshotBlazinHuman', '012': 'MugshotChildreHuman', '013': 'MugshotHellbatHuman', '014': 'MugshotDeathtanzHuman', '015': 'MugshotCubitHuman', '016': 'MugshotGlacierleHuman', '017': 'MugshotVolteelHuman', '018': 'MugshotTretistaHuman', '019': 'MugshotAnubis', '020': 'MugshotHanumachine', '021': 'MugshotBlizzack', '022': 'MugshotHarpuia', '023': 'MugshotLeviathan', '024': 'MugshotFefnir', '025': 'MugshotPhantom', '026': 'MugshotX', '027': 'MugshotCopyX', '028': 'MugshotMotherElf', '029': 'MugshotWeil', '030': 'MugshotOmegaWhite', '031': 'MugshotOmegaGold', '032': 'MugshotCiel', '033': 'MugshotCerveau', '034': 'MugshotAlouette', '035': 'MugshotAndrew', '036': 'MugshotHibou', '037': 'MugshotRocinolle', '038': 'MugshotPerroquiet', '039': 'MugshotMenart', '040': 'MugshotDoigt', '041': 'MugshotWeilMonitor', '042': 'MugshotAutruche', '043': 'MugshotPic', '044': 'MugshotHirondelle', '045': 'MugshotFaucon', '046': 'MugshotKiss', '047': 'MugshotBrain', '048': 'MugshotJoan', '049': 'MugshotRouge', '050': 'MugshotSoundOnly', '051': 'MugshotCrea', '052': 'MugshotPrea', '053': 'MugshotSoundOnly2', '054': 'MugshotColbor', '055': 'MugshotCopyXArmor', '056': 'MugshotCielBlur', '058': 'MsgBox1', '059': 'MsgBox2', '060': 'MsgBox3', '061': 'MsgBox4', '062': 'MsgBox5', '063': 'MsgBox6', '064': 'MsgBox7', '065': 'MsgBox8'}
LABELS_OBJECT = {'000': 'CommonEffect', '001': 'Object1', '002': 'Lemon', '003': 'EmotionBubble', '004': 'ShotCounter', '005': 'Gravel', '006': 'EnemyBatring', '007': 'EnemyGrandCannon', '008': 'EnemyPillarCannon', '009': 'OmegaWhiteHand', '010': 'OmegaWhiteRing', '011': 'OmegaWhiteRecover', '012': 'OmegaWhiteRubble', '013': 'EnemyShrimpolin', '014': 'MenuChipIcon', '015': 'MenuMainMenu', '016': 'EnemyIcebonIcebon', '017': 'EnemyIcebonIce', '018': 'Door2dBlue', '019': 'EnemyPantheonHunter', '020': 'EnemyPantheonGuardian', '021': 'EnemyTopGabyoall', '022': 'EnemyFlopper', '023': 'EnemyGyroCannon', '024': 'EnemySharksealX', '025': 'EnemyLamplort', '026': 'ElementEffectThunder', '027': 'ElementEffectFlame', '028': 'ElementEffectIce', '029': 'EnemyLemmingles', '030': 'EnemyLemminglesNest', '031': 'VolcanoBomb', '032': 'Object32', '033': 'FefnirFireball', '034': 'EnemyCarryarm', '035': 'ContainerContainer', '036': 'Childre36', '037': 'ChildreEarShot', '038': 'Childre38', '039': 'EnemyPantheonAqua', '040': 'EnemySnakecord', '041': 'Hammer', '042': 'EnemyPurpleNerple', '043': 'WormerBody', '044': 'WormerRockDrone', '045': 'MinigamePhantomMine', '046': 'EnemyVolcaire', '047': 'EnemyTileCannon', '048': 'BabyElf48', '049': 'BabyElf49', '050': 'BabyElf50', '051': 'BabyElf51', '052': 'BabyElf52', '053': 'EnemyShelluno', '054': 'DeathtanzRock', '055': 'DeathtanzProjectile', '056': 'EnemyHeavyCannon', '057': 'VolcanoGeyser', '058': 'VolcanoGeyserPlatform', '059': 'VolcanoLavaRiverPlatform', '060': 'ExlifeIndicator', '061': 'Object61', '062': 'EnemyBeetank', '063': 'EnemySwordy', '064': 'Iceball', '065': 'EnemyPuffyBody', '066': 'EnemyPuffyBubble', '067': 'EnemyCrossbyne', '068': 'OldResidentialFallRock', '069': 'ExSkillIcon', '070': 'BeeServer', '071': 'EnemyMellnet', '072': 'Object72', '073': 'AnubisRod', '074': 'AnubisSand', '075': 'AnubisCoffin', '076': 'EnemyPantheonZombie', '077': 'PantheonAquaModBody', '078': 'PantheonAquaModProjectile', '079': 'PantheonAquaModRock', '080': 'Object80', '081': 'MotherElf81', '082': 'MenuElfMenu', '083': 'MenuElfMenuIcon', '084': 'LocomoIfBody', '085': 'LocomoIfPlatform', '086': 'LocomoIfFlame', '087': 'LocomoIfChill', '088': 'LocomoIfIce', '089': 'GlacierleHand', '090': 'GlacierleIcicle', '091': 'CopyXFireShot', '092': 'CopyXElecShot', '093': 'CopyXNormalShot', '094': 'CopyXSlidingSpark', '095': 'CopyXChargeEffect', '096': 'CopyXReflectLaser', '097': 'CopyX97', '098': 'BlizzackIce', '099': 'BlizzackChill', '100': 'BlizzackShoulder', '101': 'Omega1wSword', '102': 'EnemyEyeCannon', '103': 'EnemyGallisni', '104': 'EnemyCapsuleCannon', '105': 'EnemyPantheonBomber', '106': 'HanumachineObj', '107': 'EnemyMothjiro', '108': 'SubArcadiaPlatform', '109': 'EnemyPantheonBase', '110': 'EnemyCarrybeeG', '111': 'Rocket', '112': 'AnatreCube', '113': 'EnemyGeneratorCannon', '114': 'EnemyKeaton', '115': 'ResistanceBaseElevatorDefault', '116': 'Deathlock', '117': 'EnemyClaveker', '118': 'LeverSwitchRed', '119': 'EnemySeimeran', '120': 'Door2dGrayHorizontal', '121': 'EnemyTurtloidS', '122': 'Door2dGrayVertical', '123': 'Teleportal', '124': 'AreaX2Platform', '125': 'WeilLaboPlatform', '126': 'EnemyPetatria', '127': 'DisabledDisk', '128': 'Object128', '129': 'Subtank2', '130': 'PrologueMob', '131': 'PrologueCutsceneMob', '132': 'PrologueCutsceneZero', '133': 'PrologueCutsceneCiel', '134': 'PhantomNinjaStar', '135': 'Phantom135', '136': 'PhantomMakibishi', '137': 'ResistanceBaseElevatorWood', '138': 'ResistanceBaseElevatorMmx', '139': 'EnergyFacilityBtn', '140': 'ResistanceMob', '141': 'Dummy141', '142': 'EnemyShotloid', '143': 'Dummy143', '144': 'ResistanceBaseCielComp0', '145': 'ResistanceBaseCielComp1', '146': 'ResistanceBaseCielComp2', '147': 'ResistanceBaseCielComp3', '148': 'ResistanceBaseCielComp4', '149': 'LogoMegaman', '150': 'LogoZ', '151': 'MissilePlatform', '152': 'MotherElf152', '153': 'VolcanoCoffin', '154': 'GiantElevatorPier', '155': 'GiantElevatorPlatform', '156': 'Object156', '157': 'Smoke157', '158': 'MinigameZero', '159': 'MinigameCopyX', '160': 'MinigamePhantomIcon', '161': 'MinigameHarpuia', '162': 'ResistanceBasePaintingMmbn', '163': 'ResistanceBaseGraffitiZero1', '164': 'ResistanceBaseGraffitiCiel', '165': 'ResistanceBaseGraffitiZero2', '166': 'ResistanceBasePaintingCiel', '167': 'LifeEnergyDefault', '168': 'LifeEnergyX', '169': 'LifeEnergyTank', '170': 'EcrystalDefault', '171': 'EcrystalBall', '172': 'EcrystalGreen', '173': 'ExlifeDefault', '174': 'ExlifeBlue', '175': 'ExlifeGreen', '176': 'ResultDiskDefault', '177': 'ResultDiskBlue', '178': 'ResultDiskRed', '179': 'Object179', '180': 'OceanChildreShip', '181': 'OceanSeaLevelButton', '182': 'Ocean182', '183': 'OceanChildreShipSonicWave', '184': 'X', '185': 'OmegaZxFloatingRock', '186': 'Object186', '187': 'ResistanceAlouette', '188': 'ResistanceKiss', '189': 'ResistanceFaucon', '190': 'ResistanceHirondelle', '191': 'ResistanceAutruche', '192': 'ResistanceRocinolle', '193': 'ResistanceDoigt', '194': 'ResistanceCerveau', '195': 'ResistanceHibou', '196': 'ResistanceAndrew', '197': 'ResistanceMenart', '198': 'ResistancePerroquiet', '199': 'ResistancePic', '200': 'Smoke', '201': 'ResistanceOperator', '202': 'ResistanceBase202', '203': 'Iceblock', '204': 'ResistanceBase204', '205': 'MissionMugshotFirst4', '206': 'MissionMugshotMiddle4', '207': 'MissionMugshotDone', '208': 'MissionMugshotLater4', '209': 'Number', '210': 'LeverSwitchYellow', '211': 'MenuBorder', '212': 'EnemyPantheonFist', '213': 'EnemyCattatank', '214': 'EnemySpearook', '215': 'Object215', '216': 'ResistanceBaseCat216', '217': 'ResistanceBaseCat217', '218': 'ResistanceBaseSeagull', '219': 'EnemyShellcrawler', '220': 'EnemyCannonHopper', '221': 'EnemyMettaur', '222': 'StructuralSteel', '223': 'LightSwitch', '224': 'Rubble', '225': 'OmegaWhiteBody', '226': 'ContainerCrashed0', '227': 'ContainerCrashed1', '228': 'ContainerCrashed2', '229': 'Subtank', '230': 'ResistanceBaseFlyingFish', '231': 'ResistanceBasePlant', '232': 'CielMinigame232', '233': 'CielMinigame233', '234': 'CielMinigame234', '235': 'Object235', '236': 'Spark', '237': 'Rock237', '238': 'Object238', '239': 'FishAngelFish', '240': 'FishSeaBream', '241': 'FishCrab', '242': 'FishSchool', '243': 'Object243', '244': 'CopyXMinigameSlot', '245': 'BossHumanHellbat', '246': 'BossHumanChildre', '247': 'BossHumanBlazin', '248': 'BossHumanDeathtanz', '249': 'BossHumanGlacierle', '250': 'BossHumanCubit', '251': 'BossHumanTretista', '252': 'BossHumanVolteel', '253': 'Object253'}

PAL_OFF = 0x61E6F4
PAL_OFFSETS = {'BZ3J': 0x61E208}

# 玩家 64 个状态的中文名
STATE_CN = ['待机', '死亡', '跑步', '冲刺', '空中', '贴墙', '蹬墙跳', '爬梯', '射击',
            '跑动射击', '冲刺射击', '空中射击', '贴墙射击', '爬梯射击', '三连斩1', '三连斩2',
            '三连斩3', '上斩', '裂天斩', '投掷刀刃', '蓄力', '跑动斩1', '跑动斩2', '冲刺斩',
            '疾风斩', '空中斩', '空中翻滚斩', '砸地', '贴墙斩', '爬梯斩', '长枪', '长枪上',
            '长枪下', '长枪空中', '长枪上空中', '长枪下空中', '长枪贴墙', '长枪爬梯', '待机2',
            '待机3', '持盾', '投盾', '持盾走', '持盾空中', '空中投盾', '持盾贴墙', '贴墙投盾',
            '持盾爬梯', '爬梯投盾', '硬直1', '硬直2', '未使用51', '传送开始', '传送结束',
            '进门', '长枪蓄力', '长枪蓄力上', '长枪蓄力下', '长枪蓄力空中', '长枪蓄力上空中',
            '长枪蓄力下空中', '长枪蓄力贴墙', '长枪蓄力爬梯', 'Omega Zero']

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

SIZES = {
    0: [(1, 1), (2, 2), (4, 4), (8, 8)],
    1: [(2, 1), (4, 1), (4, 2), (8, 4)],
    2: [(1, 2), (1, 4), (2, 4), (4, 8)],
}


def lz77(data):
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
        for bit in range(8):
            if len(out) >= size:
                break
            if flags & (0x80 >> bit):
                if p + 1 >= ln:
                    return None
                b1 = data[p]
                b2 = data[p + 1]
                p += 2
                cnt = (b1 >> 4) + 3
                disp = ((b1 & 0x0F) << 8) | b2
                s = len(out) - disp - 1
                if s < 0:
                    return None
                for _ in range(cnt):
                    out.append(out[s])
                    s += 1
                    if len(out) >= size:
                        break
            else:
                out.append(data[p])
                p += 1
    return bytes(out[:size])


class Rom:
    def __init__(self, path):
        self.path = path
        self.data = open(path, 'rb').read()
        self.n = len(self.data)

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
        if cnt <= 0 or cnt > 64:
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
        if 4 <= tpr <= 64:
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


def scan_palette_bank(rom, start=0x600000, end=0x640000):
    """扫描一段 ROM 里的 16 色调色板，返回 [(addr, colors)]"""
    out = []
    data = rom.data
    for o in range(start, min(end, rom.n) - 32, 32):
        words = [rom.u16(o + i * 2) for i in range(16)]
        if words[0] not in (0x0000, 0x4A49):
            continue
        if any(w > 0x7FFF for w in words):
            continue
        if len(set(words)) < 6:
            continue
        cols = []
        for v in words:
            cols.append(((v & 31) * 255 // 31, ((v >> 5) & 31) * 255 // 31,
                         ((v >> 10) & 31) * 255 // 31, 0))
        out.append((o, cols))
    return out


def collect_referenced_graphics(rom):
    """收集正式表引用到的所有图形结构体地址"""
    addrs = []
    for idx in range(ENTRY_COUNT):
        try:
            for g in rom.graphics(idx):
                if 'addr' in g:
                    addrs.append((g['addr'], g))
        except Exception:
            pass
    for table, limit in ((BG_TABLE, 140), (DIALOG_TABLE, 140), (OBJECT_TABLE, 260)):
        for k in range(limit):
            p = table + k * 20
            if p + 20 > rom.n:
                break
            size = rom.u32(p + 4) & 0x3FFFFF
            if size == 0:
                continue
            g = rom._gfx_entry(p)
            if g is None:
                continue
            pa = p + 12 + rom.u32(p + 12)
            psz = rom.u16(p + 16)
            if 0 <= pa < rom.n - 1024 and 16 <= psz <= 1024 and psz % 2 == 0:
                g['pal'] = rom.palette_n(pa, psz)
            g['addr'] = p
            addrs.append((p, g))
    seen = set()
    out = []
    for a, g in addrs:
        if a in seen:
            continue
        seen.add(a)
        out.append((a, g))
    return out


def export_graphic_blocks(rom, base_dir, default_pal, log=print):
    d = os.path.join(base_dir, 'graphic_blocks')
    os.makedirs(d, exist_ok=True)
    blocks = collect_referenced_graphics(rom)
    log('referenced graphics: %d' % len(blocks))
    made = 0
    for addr, g in blocks:
        img = tiles_preview(g['tiles'], g['bpp'], g['pal'] or default_pal, g.get('row', 0))
        if img is None:
            continue
        stride = 64 if g['bpp'] == 8 else 32
        img.save(os.path.join(d, '0x%06X_%dbpp_%d%s.png' % (
            addr, g['bpp'], len(g['tiles']) // stride, '_p' if g['pal'] else '')))
        made += 1
    log('graphic blocks: %d' % made)
    return made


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
OBJECT_PANIM = {84: [245, 247], 97: [97], 171: [171], 172: [172],
                176: [176], 177: [177], 178: [178]}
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
    """把若干调色板动画的帧叠到 base_pal 上，返回去重后的状态列表（含初始）。"""
    if not pids or not base_pal:
        return None
    states = [list(base_pal)] if include_base else []
    seen = {tuple(base_pal)} if include_base else set()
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
            sig = tuple(p)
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


def export_color_table(rom, table_addr, out_dir, default_pal, labels=None, log=print, limit=400):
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
        img.save(os.path.join(out_dir, '%03d_%s%s.png' % (
            k, safe_name(name), '_8bpp' if g['bpp'] == 8 else '')))
        made += 1
    log('  %s: %d' % (os.path.basename(out_dir), made))
    return made


def compose_msgbox(rom, idx, default_pal, w8=18, table=None):
    """按 src/bg0/msg_window.c 的绘制逻辑拼出对话框（8 行 x (w8+2) 列）：
    上下边 = 图块 5/6 横向铺满，左右边 = 1/2/7/7/7/7/3/4，右列 XFLIP 镜像。"""
    table = table or DIALOG_TABLE
    p = table + idx * 20
    g = rom._gfx_entry(p)
    if g is None or g['bpp'] != 4:
        return None
    tiles = g['tiles']
    pal = palette_of_entry(rom, table, idx) or default_pal
    W, H = (w8 + 2) * 8, 8 * 8
    img = Image.new('RGBA', (W, H), (0, 0, 0, 0))
    px = img.load()

    def blit(tile, cx, cy, xflip=False):
        o = tile * 32
        if o + 32 > len(tiles):
            return
        for yy in range(8):
            for xx in range(8):
                b = tiles[o + yy * 4 + xx // 2]
                v = (b & 0xF) if xx % 2 == 0 else (b >> 4)
                if not v:
                    continue
                dx = cx * 8 + (7 - xx if xflip else xx)
                dy = cy * 8 + yy
                if 0 <= dx < W and 0 <= dy < H:
                    px[dx, dy] = pal[v]

    left = (1, 2, 7, 7, 7, 7, 3, 4)
    for row in range(8):
        for cx in range(W // 8):
            if row == 0:
                blit(5, cx, row)
            elif row == 7:
                blit(6, cx, row)
        blit(left[row], 0, row)
        blit(left[row], W // 8 - 1, row, xflip=True)
    return img


def export_msgboxes(rom, out_dir, default_pal, labels=None, log=print):
    """把 DIALOG_TABLE 里的 MsgBox（20 图块 = 10x2 的 9-slice）拼成完整窗口"""
    labels = labels or {}
    os.makedirs(out_dir, exist_ok=True)
    made = 0
    for k in range(400):
        p = DIALOG_TABLE + k * 20
        if p + 20 > rom.n:
            break
        g = rom._gfx_entry(p)
        if g is None or g['bpp'] != 4 or len(g['tiles']) != 20 * 32:
            continue
        img = compose_msgbox(rom, k, default_pal)
        if img is None:
            continue
        name = labels.get('%03d' % k, 'MsgBox')
        img.save(os.path.join(out_dir, '%03d_%s.png' % (k, safe_name(name))))
        made += 1
    log('  msgbox: %d' % made)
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
    if w == 32 and map_index not in STAGE_BG_STAGE:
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
                  132: (130, [131]), 133: (130, [131])}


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
            for i, p in enumerate(states):
                img = compose_bg_map(rom, k, BG_TABLE, gfx_index=gx, pal_override=p, extra_gfx=extra)
                if img is None:
                    continue
                img.save(os.path.join(out_dir, '%03d_%s_pal%02d.png' % (k, safe_name(name), i)))
                made += 1
            covered.add(k)
            continue
        img = compose_bg_map(rom, k, BG_TABLE, gfx_index=gx, extra_gfx=extra)
        if img is None:
            continue
        img.save(os.path.join(out_dir, '%03d_%s.png' % (k, safe_name(name))))
        made += 1
        covered.add(k)
    log('  bg_map: %d' % made)
    return made, covered


# 只有图块集、没有（或拼不出）tilemap 的 UI 图形（gBgGraphics 里单独使用的那几张）
BG_PART_NAMES = {
    10: 'HP_Gauge', 14: 'Unk14', 15: 'StageClear', 16: 'GameOver', 17: 'Unk17',
    33: 'ElfCatNurse', 34: 'ElfCatAnimal', 35: 'ElfCatHacker',
    36: 'DiskBlue', 37: 'DiskRed', 39: 'ElfCatNone',
    40: 'ElfTabNurse', 41: 'ElfTabAnimal', 42: 'ElfTabHacker', 43: 'CodeName',
}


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
        img = tiles_preview(g['tiles'], g['bpp'], pal or default_pal, g.get('row', 0))
        if img is None:
            continue
        name = BG_PART_NAMES.get(k, LABELS_BG.get('%03d' % k, 'part'))
        img.save(os.path.join(out_dir, '%03d_%s.png' % (k, safe_name(name))))
        made += 1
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
    """把三套字体按字面排成图（透明底，颜色取自 ROM 调色板）"""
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
    img.save(os.path.join(out_dir, 'font_big.png'))
    made += 1
    log('  fonts: %d' % made)
    return made


def _stage_gfx(rom, addr):
    """读舞台图块集的一项 ColorGraphic（20 字节：graphic + palette）"""
    g = rom._gfx_entry(addr)
    if g is None:
        return None
    pa = addr + 12 + rom.u32(addr + 12)
    psz = rom.u16(addr + 16)
    g['dst'] = rom.data[addr + 19] if addr + 19 < rom.n else 0
    g['pal'] = None
    if 0 <= pa < rom.n - 1024 and 16 <= psz <= 256 and psz % 2 == 0:
        g['pal'] = rom.palette_n(pa, psz)
    return g


def export_stage_tilesets(rom, out_dir, log=print):
    """导出 15 个场景的全部图块集（PNG 图块表，与反编译 data/tilesets/*.png 对应）"""
    os.makedirs(out_dir, exist_ok=True)
    made = 0
    for stage, addrs in STAGE_TILESET_ADDRS:
        for i, a in enumerate(addrs):
            g = _stage_gfx(rom, a)
            if g is None or not g['pal']:
                continue
            if g['tile'] not in (0, 512):
                continue
            img = tiles_preview(g['tiles'], g['bpp'], g['pal'], g.get('row', 0))
            if img is None:
                continue
            img.save(os.path.join(out_dir, '%s%d.png' % (stage, i)))
            made += 1
    log('  stage tilesets: %d' % made)
    return made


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
STAGE_BG_PAIR = {106: (2, 3), 107: (2, 3), 108: (2, 3)}


def compose_stage_map(rom, map_index, stage):
    """舞台背景层：tilemap 的图块来自该场景的图块集（tile<512 用 tileset[0]，
    >=512 用 tileset[1]）。同一个场景有多套图块集，按“图块号能放下 + 调色板 bank
    能覆盖”挑最合适的一套。"""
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


def export_stage_bg(rom, out_dir, log=print):
    """舞台背景层（43~98 / 106~108）。每张是 32×32 或小块的 tilemap，
    游戏里按 layer/相机拼到 512×256 的 BG 上并滚动/循环。"""
    os.makedirs(out_dir, exist_ok=True)
    made = 0
    for k in sorted(STAGE_BG_STAGE):
        try:
            img = compose_stage_map(rom, k, STAGE_BG_STAGE[k])
        except Exception:
            img = None
        if img is None:
            continue
        name = STAGE_BG_NAMES.get(k, 'BG_%d' % k)
        img.save(os.path.join(out_dir, '%03d_%s.png' % (k, name)))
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
    need = {}
    for mm in metas:
        mx = 0
        for (a, x, y) in mm['subs']:
            tw, th = SIZES[(a >> 14) & 3][(a >> 12) & 3]
            mx = max(mx, (a & 0x3FF) + tw * th)
        need[mm['sheet']] = max(need.get(mm['sheet'], 0), mx)
    out = [g0]
    n0 = len(g0['tiles']) // (64 if g0['bpp'] == 8 else 32)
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
        sdir = os.path.join(out_dir, '%03d_%s' % (idx, safe_name(name)))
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
# 结构体里的调色板是动画开始前的底色，游戏里看到的是调色板动画的各帧，
# 所以按调色板帧拆成 pal00.. 多套导出（同 object_frames 的做法）。
#   184 exceed_buster -> PANIM_167 @0x2C0 (OBJ bank 6)
#   185 binding_ball  -> PANIM_170 @0x2C0 (OBJ bank 6)
#   186 spark_chaser  -> PANIM_168 @0x2E0 (OBJ bank 7)
#   187 triple_laser  -> PANIM_169 @0x300 (OBJ bank 8)
CHARA_PANIM = {184: [167], 185: [170], 186: [168], 187: [169]}
# 默认帧（脚本顺序）：185 用 PANIM_170 的第 4 帧——红外圈/白/黄/橙/暗红芯，
# 即游戏截图里那颗环状球的颜色；其它帧仍然保留在 pal00..pal09 里。
CHARA_PANIM_DEFAULT = {185: 4}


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
            if idx < 64:
                # 角色：默认 none 身体；Omega Zero（idx 63）用 omega 套
                chip = 8 if name == 'omega_zero' else 0
                zp = rom.palette_n(ZERO_PAL_BASE + chip * 32, 32)
                for _g in gfx:
                    _g['pal'] = zp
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
        sdir = os.path.join(base, safe_name(label))
        made = 0
        variants = 0
        if is_weapon:
            pal_variants = weapon_pal_variants(rom, idx, gfx)
        elif idx in CHARA_PANIM:
            _states = panim_states(rom, CHARA_PANIM[idx], gfx[0].get('pal'), include_base=False)
            if _states:
                pal_variants = [('pal%02d' % i, [dict(_g, pal=_p) for _g in gfx])
                                for i, _p in enumerate(_states)]
                _d = CHARA_PANIM_DEFAULT.get(idx)
                if _d is not None and _d < len(_states):
                    pal_variants.insert(0, (None, [dict(_g, pal=_states[_d]) for _g in gfx]))
            else:
                pal_variants = [(None, gfx)]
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
                                                              ' x%d套' % len(pal_variants) if is_weapon and len(pal_variants) > 1 else '', made))

    try:
        export_object_sets(rom, os.path.join(base, 'object_frames'), default_pal,
                           do_sheets=False, log=log)
    except Exception as _e:
        log('object frames failed: %s' % _e)

    if do_tables:
        try:
            log('exporting bg maps / msgbox / dialog ...')
            export_color_table(rom, DIALOG_TABLE, os.path.join(base, 'dialog'),
                               default_pal, LABELS_DIALOG, log=log)
            nmaps, covered = export_bg_maps(rom, os.path.join(base, 'bg_map'), log=log)
            export_bg_parts(rom, os.path.join(base, 'bg_parts'), covered, default_pal, log=log)
            export_stage_tilesets(rom, os.path.join(base, 'stage_tilesets'), log=log)
            export_stage_bg(rom, os.path.join(base, 'stage_bg'), log=log)
            export_fonts(rom, os.path.join(base, 'font'), log=log)
            export_zero3d(rom, os.path.join(base, 'zero3d'), log=log)
            export_msgboxes(rom, os.path.join(base, 'dialog'), default_pal,
                            LABELS_DIALOG, log=log)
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
            icon = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'ico.png')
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
    root = tk.Tk()
    App(root)
    root.mainloop()
