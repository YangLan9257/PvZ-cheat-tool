# -*- coding: utf-8 -*-
"""
Plants vs. Zombies 1.2.0.1096 (Steam GOTY) 透视 + 多功能修改器

本版修复(已对照 1.2.0.1096 真实反汇编):
  - 开火机制: Plant::Update 只在 plant+0x48 == 1(空闲) 时才走开火逻辑
    (0x4697E8)，开火行直接取 plant+0x1C。所以本行没僵尸时植物永远不出弹——
    这也是"开了追踪却要等本行来僵尸才生效"的根因。
    现在在植物空闲时把行临时借给目标行、并把 mLaunchCounter(+0x58) 清零，
    由游戏自己按目标行出弹，下一轮再还原，于是任何射手都能像香蒲一样打全场。
  - 缩短发射间隔: 直接压缩 mLaunchRate(+0x5C)(开火后计数器重装填为 rate-rand(15))，
    但开火判定每帧都跑、不等攻击动画播完，rate 低于该植物动画长度就会抽搐且不出弹，
    所以按 Shoot(0x465220) 里设置的 mShootingCounter 逐种植物保留下限。
  - 子弹追踪: 统一改写为直行类运动 + 外部速度引导，瞄准僵尸命中盒中心、
    把子弹所在行同步到目标行，并压平投掷类子弹的高度。
  - 界面: 阳光/僵尸/植物/花园等信息竖排贴在游戏窗口右侧外面、垂直居中(背景透明)；
    控制面板放在游戏窗口左侧外面。
  - 刷新小推车: 逐行检查, 该行已有推车就跳过, 只补缺的行走(游戏原生
    mower_restore 是整行无差别新建, 会把已有行叠出第二辆, 这里补完删掉多余的)。
"""
import ctypes
import os
import random
import struct
import subprocess
import sys
import time

try:
    import pymem
    import win32gui
except ImportError:
    print("缺少依赖, 请先执行: pip install pymem pywin32")
    raise SystemExit(1)

# ---- 1.2.0.1096 offset table ----
IMAGE_BASE_PREFERRED = 0x400000
EXPECTED_PE_TIMESTAMP = 0x4D02B058
LWN_ADDR = 0x731C50
OFF_BOARD = 0x868
OFF_GAME_UI = 0x91C
OFF_GAME_MODE = 0x918
OFF_USER_DATA = 0x94C

UD_NUM_POTTED = 0x37C
UD_POTTED = 0x388
UD_TREE_HEIGHT = 0x120
UD_PURCHASES = 0x1EC
UD_FERTILIZER = 0x224
UD_BUG_SPRAY = 0x228
UD_PHONOGRAPH = 0x22C
UD_CHOCOLATE = 0x254
UD_TREE_FOOD = 0x25C
PURCHASE_COUNT_OFFSET = 1000
# 金币: player_info+0x54。存档里以 10 为单位存，显示值 = 字段 × 10
# (pvztools writes.money 同样的换算: 读 *10, 写 //10)，字段上限 99999 → 显示 999,990。
# 注意 +0x50 是冒险关卡(level)，不是金币。
COINS_OFF = 0x54
COINS_UNIT = 10
COINS_RAW_MAX = 99999
ADVENTURE_LEVEL_OFF = 0x50

# 花园消耗品(疯狂戴夫商店有售): (键, UserData 偏移, 显示名, 商店单价, "补满"目标)
# 库存字段的编码是 1000+数量 —— 反汇编 0x4152E0 里"有没有道具"用的就是
# cmp [userdata+0x224], 0x3E8（jg 才算有），所以 1000 是零点、超出部分才是持有数；
# 使用道具时对应字段 dec(肥料 0x52DA8B / 杀虫剂 0x52DB83 / 巧克力 0x52D6A5)。
# 留声机(+0x22C)是一次性解锁，只有 0/1，不累计。
# 单价即商店标价，想改价直接改这里即可。
GARDEN_ITEMS = (
    ("fertilizer", UD_FERTILIZER, "肥料", 750, 20),
    ("bug_spray", UD_BUG_SPRAY, "杀虫剂", 1000, 20),
    ("phonograph", UD_PHONOGRAPH, "留声机", 1000, 1),
    ("chocolate", UD_CHOCOLATE, "巧克力", 1000, 10),
    ("tree_food", UD_TREE_FOOD, "智慧树肥", 2500, 10),
)

POT_STRIDE = 0x58
POT_SEED = 0x0
POT_GARDEN = 0x4
POT_X = 0x8
POT_Y = 0xC
POT_FACING = 0x10
POT_LAST_WATERED = 0x18
POT_DRAW_VARIATION = 0x20
POT_AGE = 0x24
POT_TIMES_FED = 0x28
POT_FEEDINGS_PER_GROW = 0x2C
POT_NEED = 0x30
POT_LAST_FULFILLED = 0x38
POT_LAST_FERTILIZED = 0x40
POT_LAST_CHOCOLATE = 0x48
MAX_POTTED_PLANTS = 200

GARDEN_MAIN, GARDEN_MUSHROOM, GARDEN_WHEELBARROW, GARDEN_AQUARIUM = 0, 1, 2, 3
GARDEN_NAMES = ("温室", "蘑菇园", "小车", "水族馆")
AGE_SPROUT, AGE_SMALL, AGE_MEDIUM, AGE_FULL = 0, 1, 2, 3
AGE_NAMES = ("幼苗", "小花", "中花", "大花")
NEED_NONE, NEED_WATER, NEED_FERTILIZER, NEED_BUGSPRAY, NEED_PHONOGRAPH = 0, 1, 2, 3, 4
NEED_NAMES = {0: "无", 1: "缺水", 2: "缺肥", 3: "除虫", 4: "音乐"}

NOCTURNAL_SEEDS = {8, 9, 10, 11, 12, 13, 14, 15, 31}
MUSHROOM_SEEDS = NOCTURNAL_SEEDS | {24, 42}
AQUATIC_SEEDS = {16, 19, 24}

OFF_ZOMBIE_ARRAY = 0xA8
OFF_ZOMBIE_MAX = 0xAC
OFF_PLANT_ARRAY = 0xC4
OFF_PLANT_MAX = 0xC8
OFF_SCENE = 0x5564
OFF_SUN = 0x5578

ZOMBIE_STRIDE = 0x168
Z_ROW = 0x1C
Z_TYPE = 0x24
Z_PHASE = 0x28
Z_X = 0x2C
Z_Y = 0x30
Z_CHILL = 0xAC
Z_BUTTER = 0xB0
Z_FREEZE = 0xB4
Z_HYPNOTIZED = 0xB8
Z_BA = 0xBA
# 0xBD: 该僵尸是否站在水池格里。
Z_IN_POOL = 0xBD
# 0xBE: 引擎命中判定里的"特殊状态"标志(气球飘在空中、矿工在地下等)。
# 反汇编 0x475072: `cmp byte [zombie+0xBE],0`, 非 0 时普通子弹直接跳过。
Z_MASK = 0xBE
# 0x51: 潜水僵尸的"露头"标志。反汇编 Zombie::CanBeHit(0x5466CE):
#   类型==11(潜水) && in_pool && [+0x51]==0  → 判定为沉在水下, 返回"打不到";
#   它浮出水面啃植物时 +0x51 非 0, 这时才吃子弹。
Z_SURFACED = 0x51
Z_BODY_HP = 0xC8
Z_BODY_MAX = 0xCC
Z_HELM_HP = 0xD0
Z_HELM_MAX = 0xD4
Z_SHIELD_HP = 0xD8
Z_SHIELD_MAX = 0xDC
Z_DEAD = 0xEC
Z_SIZE = 0x11C

PLANT_STRIDE = 0x14C
P_X = 0x8
P_Y = 0xC
P_ROW = 0x1C
P_TYPE = 0x24
P_COL = 0x28
P_HP = 0x40
P_MAX_HP = 0x44
P_SLEEP = 0x143
P_SLEEP_ANIM = 0xAC
P_LAUNCH_COUNTER = 0x58
P_LAUNCH_RATE = 0x5C
# 植物状态门: Plant::Update 只在 +0x48 == 1(空闲) 时才跑开火逻辑(0x4697E8)，
# 正在播攻击动画时计数器不会递减，这时去强制开火是无效的，要等它播完。
P_ANIM_STATE = 0x48

# 子弹追踪: 统一改写为直行类运动，由引擎每帧按 mVelX/mVelY 推进位移，
# 脚本周期性把速度方向改写为"指向最近僵尸命中盒中心"。
# 不使用 MOTION_HOMING(9)：它依赖精确的 TargetZombieID，外部脚本拿不到，
# 会导致子弹原地停住。
OFF_PROJ_ARRAY = 0xE0
OFF_PROJ_MAX = 0xE4
PROJECTILE_STRIDE = 0x94
PJ_ROW = 0x1C
PJ_X = 0x30
PJ_Y = 0x34
PJ_Z = 0x38
PJ_VEL_X = 0x3C
PJ_VEL_Y = 0x40
PJ_VEL_Z = 0x44
PJ_DEAD = 0x50
PJ_MOTION = 0x58
PJ_TYPE = 0x5C
HOMING_TRACK_MOTION = 7  # 直行类运动: 引擎会正常按速度积分，不会停住
HOMING_SPEED = 3.33      # 与普通豌豆同速(像素/帧)
TRACKABLE_PROJECTILE_TYPES = {0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 12}
# 投掷类子弹(卷心菜/西瓜/冰瓜/玉米粒/黄油)原本靠 z 高度落地判定命中，
# 改成直行后需要把 z 压到地面，否则会一直飘在空中打不到僵尸。
LOB_PROJECTILE_TYPES = {2, 3, 5, 10, 12}
# 不再按僵尸类型一刀切地排除目标: 潜水僵尸浮出水面、矿工钻出地面、气球被打掉时
# 都能被直行弹命中, 按类型排掉会让这些时机完全失去追踪。改由下面的"卡住清理"
# 兜底: 打不中的子弹贴着目标磨蹭一会儿就清掉, 不会绕圈也不会越积越多。
# 清理: 子弹贴着目标(<=55px)超过 0.35s 还在、或 1.5s 内一次都没能更接近目标，
# 判定为"打不中"，直接把 mDead 置 1 让它消失。
HOMING_STUCK_RADIUS = 55.0
HOMING_STUCK_SECONDS = 0.35
HOMING_STALL_SECONDS = 1.5

OFF_COIN_ARRAY = 0xFC
OFF_COIN_MAX = 0x100
COIN_STRIDE = 0xD8
COIN_DEAD = 0x38
COIN_COLLECTING = 0x50
COIN_TYPE = 0x58
LOOT_TYPES = {1, 2, 3, 4, 5, 6}
ADVENTURE_FINISHED_OFF = 0x58

SHOOTER_TYPES = {0, 5, 7, 8, 10, 13, 18, 24, 26, 28, 29, 32, 34, 39, 40, 42, 43, 44}

# "缩短发射间隔": 直接压缩 mLaunchRate(+0x5C)。
# 反汇编(0x465BE0): 每帧 dec mLaunchCounter(+0x58)，减到 <=0 就重装填
# mLaunchRate - rand(15) 并立刻开火，所以 mLaunchRate 就是发射间隔(帧, 100 帧/秒)。
# 注意调用点(0x4697E8)只判 plant+0x48 == 1，而这个字段是构造时(0x463FF9)从
# gPlantDefs+0x18 拷进来的"是否射手"标志(射手恒 1/其余 0)，并不代表动画是否播完
# —— 开火判定每帧都会跑。
# 开火时 Shoot(0x465220) 会把 mShootingCounter(+0x90) 重设成该植物的攻击动画长度：
# 豌豆类 35、小喷菇/仙人掌 29、胆小菇 25、双发的第二发 26、大喷菇 50、香蒲 50、
# 卷心菜 32、玉米 30、西瓜 36、机枪射手 100、忧郁菇 200。
# 因此 rate 一旦低于动画长度，下一轮就会把播到一半的动画打断重播 —— 表现就是
# 植物抽搐、而且这一发不出弹(旧版把大喷菇/机枪/忧郁菇/双发压到 40~66 正是这个原因)。
# 另外重装填范围是 rate-14..rate，下限还要再加 14 帧，再留 1 帧余量。
SHOOT_INTERVAL_FACTOR = 1.0 / 3.0
# 下限 = 攻击动画长度 + 15(帧)。双发/裂荚的第二发既受"计数器==25 才出弹"约束，
# 又要让第二发那段 26 帧动画播完，所以取 25 + 26 + 15 ≈ 70。
# 忧郁菇动画 200 帧、本身间隔就 200，等于不可加速，这里给 215 让它保持原速。
SHOOTER_MIN_RATE = {
    0: 50,    # 豌豆射手(动画 35)
    5: 50,    # 寒冰射手(动画 35)
    7: 70,    # 双发射手(第二发动画 26, 还要求计数器跨过 25)
    8: 50,    # 小喷菇(动画 29)
    10: 65,   # 大喷菇(动画 50)
    13: 40,   # 胆小菇(动画 25)
    18: 55,   # 三线射手
    24: 50,   # 海蘑菇(动画 35)
    26: 45,   # 仙人掌(动画 29)
    28: 70,   # 裂荚射手(同双发)
    29: 50,   # 杨桃(动画 35)
    32: 50,   # 卷心菜投手(动画 32)
    34: 45,   # 玉米投手(动画 30)
    39: 55,   # 西瓜投手(动画 36)
    40: 115,  # 机枪射手(动画 100)
    42: 215,  # 忧郁菇(动画 200, 等于不可加速)
    43: 65,   # 香蒲(动画 50, 追加刺在计数器==50 出)
    44: 55,   # 冰西瓜(动画 36)
}
DEFAULT_MIN_RATE = 50


TANGLE_KELP_FIX_ADDR = 0x46DC4F
TANGLE_KELP_FIX_ORIG = b"\x0F\x84\xCF\x00\x00\x00"
TANGLE_KELP_FIX_ON = b"\x90" * 6
# "卡牌无限制"只做一件事: 紫卡不再要求"先有基础植物", 其余底层规则(地形、一格一株、
# 升级替换)全部保持原样。只改两个站点:
# 1) 0x421390  卡片可用性: 检查场上有没有基础植物(双发/荷叶...), 直接返回 true
# 2) 0x41197A  空格子 + 紫卡原本直接返回 8(不能种)。改成跳到 0x41198B 那一段:
#    香蒲仍查"这一格是不是水格"(0x410280: tile==3), 其余紫卡(含玉米炮)返回 0
#    —— 于是紫卡像普通植物一样种在空地上, 地形照旧。
#    玉米炮(0x2F)占两格, 0x41198B 原本调 0x410ad0 要求"两格都是玉米投手"; 无限制下
#    这样等于种不下去, 所以把那次 call 换成下面的自写校验(见 COB_CHECK_*)。
# 以下两个站点明确不动(改了就出事):
# 0x4118DB (Board::CanPlantAt: "格子上的植物不是要求的底座 → 失败" 的 je)
#    抹掉它会让"种到别的植物身上"通过校验, 但游戏不会删掉原植物 → 一格里叠两株植物。
# 0x469860 (逐格"底座是否合法")
#    植物绘制/升级预览也调它(0x413DF6), 恒真会让所有植物在持卡时闪黑影。
#    这两个地址只留作"关闭功能时把老版本残留的补丁还原"。
UPGRADE_FREE_ADDR = 0x421390
UPGRADE_FREE_ORIG = b"\x51\x53\x57"
UPGRADE_FREE_ON = b"\xB0\x01\xC3"
CANPLANT_UPGRADE_ADDR = 0x41197A
CANPLANT_UPGRADE_ORIG = b"\x74\x46"
CANPLANT_UPGRADE_ON = b"\xEB\x0F"
# 3) 0x41198E 这个 jne 是"种子是玉米炮就走两格校验"的分支, 必须保留; 真正要看的是
#    它下面那句 call —— 原来的 0x410ad0 已换成 COB_CHECK_STUB(见下)。
#    曾经把它改成 EB 1C 直接跳过, 会越过墓碑/相邻植物种下去把人家盖掉, 所以只留原字节,
#    用于关闭时还原老版本残留的"跳过"补丁。
CANPLANT_COB_ADDR = 0x41198E
CANPLANT_COB_ORIG = b"\x75\x1C"
CANPLANT_COB_ON = b"\xEB\x1C"
# 玉米炮占"点击格 + 右一格", 所以两格都要干净才准种:
#   1) 两格都不能有植物(植物数组 0xC4/0xC8, 用游戏自己的 GetPlantAt 0x4107B0 查)
#   2) 两格的地块类型(board+0x180, [col*6+row])不能是 0(棋盘外) 或 2(不可种地块)
#   3) 两格都不能有占格物(墓碑/梯子/花瓶: 列表指针 board+0x134, 数量 board+0x144,
#      步长 0xEC, +8 是类型(0=空槽), +0x10/+0x14 是列/行)
# 判定写在 0x6D4EA0: .text 虚拟长度(0x6D4E9C)之后、同一页零填充区, 没有真实代码。
# 入口 ecx=board, [esp+4]=列, [esp+8]=行, 出口 al=1 可种 / 0 不可种, ret 8。
COB_CHECK_STUB_ADDR = 0x6D4EA0
COB_CHECK_CALL_ADDR = 0x411996
COB_CHECK_CALL_ORIG = b"\xE8\x35\xF1\xFF\xFF"
COB_CHECK_CALL_ON = b"\xE8\x05\x35\x2C\x00"
COB_CHECK_STUB = (
    b"\x53\x56\x57\x55"                      # push ebx/esi/edi/ebp
    b"\x83\xEC\x0C"                          # sub  esp,0xC   局部: c / 行 / 右格列
    b"\x8B\xE9"                              # mov  ebp,ecx          board
    b"\xFF\x74\x24\x24"                      # push dword [esp+0x24] (行)
    b"\xFF\x74\x24\x24"                      # push dword [esp+0x24] (列)
    b"\xE8\x1A\xBC\xD3\xFF"                  # call 0x410AD0  原生"两格都是玉米投手"
    b"\x84\xC0\x74\x18"                      # test al,al / je 自判   (原生不通过)
    b"\xB0\x01\x83\xC4\x0C\x5D\x5F\x5E\x5B\xC2\x08\x00"   # 可种: al=1 返回
    b"\x30\xC0\x83\xC4\x0C\x5D\x5F\x5E\x5B\xC2\x08\x00"   # 不可种: al=0 返回
    # 自己判: 两格都必须"没有植物 + 地块可种 + 没有墓碑/梯子/花瓶"
    b"\x8B\x44\x24\x20"                      # mov  eax,[esp+0x20]   列
    b"\x89\x04\x24"                          # mov  [esp],eax        c = 列
    b"\x89\x44\x24\x08"                      # mov  [esp+8],eax
    b"\xFF\x44\x24\x08"                      # inc  dword [esp+8]    右格列
    b"\x8B\x44\x24\x24"                      # mov  eax,[esp+0x24]   行
    b"\x89\x44\x24\x04"                      # mov  [esp+4],eax
    b"\x8B\x04\x24"                          # mov  eax,[esp]
    b"\x83\xF8\x07\x7F\xD5"                  # cmp  eax,7 / jg 不可种  (右格出界)
    # loop: 逐格检查
    b"\x8B\x04\x24\x50"                      # mov eax,[esp] / push eax
    b"\x8B\x5C\x24\x08\x8B\xD5"              # ebx=行, edx=board
    b"\xE8\xB0\xB8\xD3\xFF"                  # call 0x4107B0 (GetPlantAt)
    b"\x85\xC0\x75\xC2"                      # 有植物 -> 不可种
    b"\x8B\x04\x24\x6B\xC0\x06"              # imul eax,eax,6
    b"\x03\x44\x24\x04"                      # add  eax,[esp+4]      +行
    b"\x8B\x84\x85\x80\x01\x00\x00"          # mov eax,[ebp+eax*4+0x180]
    b"\x83\xF8\x02\x74\xAC"                  # 地块==2 -> 不可种
    b"\x85\xC0\x74\xA8"                      # 地块==0 -> 不可种
    b"\x8B\x7C\x24\x04\x8B\x04\x24"          # edi=行, eax=列
    b"\x8B\x95\x34\x01\x00\x00"              # mov edx,[ebp+0x134]
    b"\x85\xD2\x74\x2C"                      # 没有占格物 -> 下一格
    b"\x8B\xB5\x44\x01\x00\x00"              # mov esi,[ebp+0x144]
    b"\x85\xF6\x7E\x22"                      # 数量<=0 -> 下一格
    b"\x69\xF6\xEC\x00\x00\x00\x03\xF2"      # esi = 末尾指针
    # gloop: 扫占格物(+8 类型, +0x10 列, +0x14 行)
    b"\x83\x7A\x08\x00\x74\x0A"              # 空槽 -> 下一个
    b"\x39\x42\x10\x75\x05"                  # 列不同 -> 下一个
    b"\x39\x7A\x14\x74\x22"                  # 行列相同 -> 不可种
    b"\x81\xC2\xEC\x00\x00\x00\x3B\xD6\x72\xE6"   # 下一个 / 循环
    # next: 换下一格
    b"\xFF\x04\x24\x8B\x04\x24"
    b"\x3B\x44\x24\x08\x7E\x8A"              # c <= 右格列 -> loop
    b"\xB0\x01\x83\xC4\x0C\x5D\x5F\x5E\x5B\xC2\x08\x00"   # 可种
    b"\x30\xC0\x83\xC4\x0C\x5D\x5F\x5E\x5B\xC2\x08\x00"   # 不可种
)
COB_CHECK_STUB_ORIG = b"\x00" * len(COB_CHECK_STUB)
CANPLANT_BASE_ADDR = 0x4118DB
CANPLANT_BASE_ORIG = b"\x74\x0D"
CANPLANT_BASE_ON = b"\x90\x90"
UPGRADE_BASE_ADDR = 0x469860
UPGRADE_BASE_ORIG = b"\x55\x8B\xEC\x83\xE4\xF8"
UPGRADE_BASE_ON = b"\xB0\x01\xC2\x04\x00\x90"

AUTO_COLLECT_ADDR = 0x4352F2
AUTO_COLLECT_OFF = 0x75
AUTO_COLLECT_ON = 0xEB

# 植物定义表 gPlantDefs(0x726988): 每项 0x24 字节, 偏移 0 是阳光价格。
# 免阳光就是把这张表的价格清零 —— 只影响"要花多少阳光", 不碰冷却和紫卡前置。
PLANT_DEF_TABLE = 0x726988
PLANT_DEF_STRIDE = 0x24
PLANT_DEF_COUNT = 49

OFF_VASE_ARRAY = 0x134
VASE_STRIDE = 0xEC
VASE_VISIBLE = 0x4C
OFF_VASE_COUNT = 0x144

# 小推车: board+0x118 是对象池基址, 对象内联连续存放(步长 0x48)
OFF_MOWER_PTR = 0x118
OFF_MOWER_COUNT = 0x11C
MOWER_STRIDE = 0x48
MOWER_ROW = 0x14
MOWER_DEAD = 0x30
MOWER_SLOT_MAX = 12

HIDE_ON_BODY_HP_LE_ZERO = True
FILTER_BY_PHASE = False
DEAD_PHASES = set()
HIDE_ON_BA_ZERO = True
HIDE_ON_BA_ONLY_ON_FIELD = True

SUN_TARGET = 9999
PLANT_INVINCIBLE_HP = 9999
ZHP_CYCLE = [270, 500, 1000, 5000, 9999]

CLIENT_W, CLIENT_H = 800, 600
LAWN_TOP = 80
ROW_HEIGHT = 85
ZOMBIE_ROW_Y0 = 50
ZOMBIE_ROW_DY = 100

ZOMBIE_NAMES = [
    "普僵", "旗帜", "路障", "撑杆", "铁桶", "读报", "铁门", "橄榄",
    "舞王", "伴舞", "鸭子", "潜水", "冰车", "雪橇", "海豚", "小丑",
    "气球", "矿工", "跳跳", "雪人", "蹦极", "扶梯", "投篮", "白眼",
    "小鬼", "僵王", "豌豆", "坚果", "辣椒", "机枪", "倭瓜", "高墙", "红眼",
]

PLANT_NAMES = [
    "豌豆", "向日葵", "樱桃炸弹", "坚果墙", "土豆雷", "寒冰射手", "大嘴花",
    "双发射手", "小喷菇", "阳光菇", "大喷菇", "墓碑吞噬者", "魅惑菇", "胆小菇",
    "寒冰菇", "毁灭菇", "睡莲", "窝瓜", "三线射手", "缠绕水草", "火爆辣椒",
    "地刺", "火炬树桩", "高坚果", "海蘑菇", "路灯花", "仙人掌", "三叶草",
    "裂荚射手", "杨桃", "南瓜头", "磁力菇", "卷心菜投手", "花盆", "玉米投手",
    "咖啡豆", "大蒜", "叶子保护伞", "金盏花", "西瓜投手", "机枪射手",
    "双子向日葵", "忧郁菇", "香蒲", "冰西瓜", "吸金磁", "地刺王",
    "玉米加农炮", "模仿者",
]

BOX_SIZE = {25: (190, 150), 24: (42, 60), 16: (46, 110), 12: (110, 90), 13: (120, 90)}
DEFAULT_BOX = (62, 100)
BOX_OFFSET_X = 20
THREAT_TYPES = (23, 32, 25)
SNORKEL_ZOMBIE = 11


def zombie_hittable(z):
    """这个僵尸此刻能不能被普通子弹打中(照搬 Zombie::CanBeHit 0x5466CE 的判据)。

    - 潜水僵尸(类型 11)在水池里、+0x51 == 0 时是"沉在水下", 打不到;
      它浮出水面啃植物时 +0x51 非 0, 这期间才是正常目标。
    - +0xBE 非 0 的特殊状态(气球飘在空中、矿工在地下...)同样要吃特殊子弹才打得到。
    """
    if z.get("mask"):
        return False
    if z.get("type") == SNORKEL_ZOMBIE and z.get("in_pool") and not z.get("surfaced"):
        return False
    return True

COLOR_SPECIAL = "#ff3b30"
COLOR_ARMOR = "#ff9500"
COLOR_NORMAL = "#00e676"
COLOR_PLANT = "#00d4ff"
COLOR_PLANT_HURT = "#ffd60a"
COLOR_GARDEN = "#c792ea"
TEXT_OUTLINE = "#141414"

PANEL_BG = "#0b1622"
PANEL_LINE = "#1f3a52"
PANEL_ROW = "#12263a"
PANEL_TEXT = "#d8eefc"
PANEL_DIM = "#7fa6c0"
PANEL_ON = "#00e676"
PANEL_OFF = "#54708a"

VK_F1, VK_F2, VK_F3, VK_F4, VK_F5, VK_F6 = 0x70, 0x71, 0x72, 0x73, 0x74, 0x75
VK_F7, VK_F8, VK_F9, VK_F10, VK_F11, VK_F12 = 0x76, 0x77, 0x78, 0x79, 0x7A, 0x7B
VK_CONTROL = 0x11


def _set_noactivate(root):
    try:
        user32 = ctypes.windll.user32
        root.update_idletasks()
        hwnd = user32.GetParent(root.winfo_id()) or root.winfo_id()
        GWL_EXSTYLE = -20
        WS_EX_NOACTIVATE = 0x08000000
        WS_EX_TOOLWINDOW = 0x00000080
        ex = user32.GetWindowLongW(hwnd, GWL_EXSTYLE)
        user32.SetWindowLongW(hwnd, GWL_EXSTYLE,
                              ex | WS_EX_NOACTIVATE | WS_EX_TOOLWINDOW)
        return hwnd
    except Exception as e:
        print("设置 NOACTIVATE 失败:", e)
        return None


def _localtime(ts):
    try:
        return time.localtime(ts)
    except (OSError, OverflowError, ValueError):
        return None


def _fulfilled_today(now, last_fulfilled):
    if now - last_fulfilled < 3600:
        return True
    a = _localtime(now)
    b = _localtime(last_fulfilled)
    if a is None or b is None:
        return False
    return a.tm_year <= b.tm_year and a.tm_yday <= b.tm_yday


def _should_refresh_need(now, last_watered):
    if now - last_watered < 3600:
        return False
    a = _localtime(now)
    b = _localtime(last_watered)
    if a is None or b is None:
        return True
    return a.tm_year > b.tm_year or a.tm_yday > b.tm_yday


def pot_need(seed, garden, age, times_fed, feedings_per_grow, need_field,
             last_watered, last_fulfilled, last_fertilized, now):
    if age != AGE_SPROUT and seed in NOCTURNAL_SEEDS and garden == GARDEN_MAIN:
        return NEED_NONE
    if garden == GARDEN_WHEELBARROW:
        return NEED_NONE
    too_long = (now - last_watered) > 15
    too_short = (now - last_watered) < 3
    if (now - last_fertilized) < 3600 or _fulfilled_today(now, last_fulfilled):
        return NEED_NONE
    if seed in AQUATIC_SEEDS and age != AGE_SPROUT:
        if age == AGE_FULL:
            if _should_refresh_need(now, last_watered):
                return NEED_NONE
            return need_field
        return NEED_FERTILIZER if garden == GARDEN_AQUARIUM else NEED_NONE
    if not too_long:
        return NEED_NONE
    if times_fed < feedings_per_grow:
        return NEED_WATER
    if too_short:
        return NEED_NONE
    if age != AGE_FULL:
        return NEED_FERTILIZER
    if _should_refresh_need(now, last_watered):
        return NEED_NONE
    if need_field != NEED_NONE:
        return need_field
    return NEED_WATER


def _pot_unpack(raw, base=0):
    seed, garden, _gx, _gy, _facing = struct.unpack_from("<iiiii", raw, base)
    last_watered = struct.unpack_from("<q", raw, base + POT_LAST_WATERED)[0]
    _var, age, times_fed, feedings, need_field = struct.unpack_from("<iiiii", raw, base + 0x20)
    last_fulfilled, last_fert, _choc = struct.unpack_from("<qqq", raw, base + POT_LAST_FULFILLED)
    return (seed, garden, age, times_fed, feedings, need_field,
            last_watered, last_fulfilled, last_fert)


def enable_dpi_awareness():
    try:
        ctypes.windll.shcore.SetProcessDpiAwareness(1)
    except Exception:
        try:
            ctypes.windll.user32.SetProcessDPIAware()
        except Exception:
            pass


def is_admin():
    try:
        return bool(ctypes.windll.shell32.IsUserAnAdmin())
    except Exception:
        return False


def _shell_execute_runas(exe, params, cwd):
    return ctypes.windll.shell32.ShellExecuteW(None, "runas", exe, params, cwd, 1)


def ensure_admin(argv):
    low = [a.lower() for a in argv]
    if is_admin() or "--no-elevate" in low or "--elevated" in low:
        return
    frozen = getattr(sys, "frozen", False)
    extra = ["--elevated"]
    if any(a in ("--info", "--watch") for a in argv):
        extra.append("--pause")
    if frozen:
        exe = sys.executable
        args = [a for a in argv[1:] if a != "--no-elevate"] + extra
    else:
        exe = sys.executable
        args = [os.path.abspath(sys.argv[0])] + [a for a in argv[1:] if a != "--no-elevate"] + extra
    params = subprocess.list2cmdline(args)
    try:
        rc = _shell_execute_runas(exe, params, os.getcwd())
    except Exception as e:
        print("提权启动失败:", e)
        return
    if rc > 32:
        raise SystemExit(0)
    print("需要管理员权限, 但提权启动失败, 继续以当前权限运行。")


def _process_candidates():
    names = []
    try:
        for pe in pymem.process.list_processes():
            n = pe.szExeFile
            if isinstance(n, bytes):
                n = n.decode("mbcs", errors="ignore")
            n = str(n)
            low = n.lower()
            if low.startswith("popcapgame") and low not in [x.lower() for x in names]:
                names.append(n)
    except Exception:
        pass
    for n in ("popcapgame1.exe", "popcapgame2.exe", "popcapgame3.exe", "PlantsVsZombies.exe"):
        if n.lower() not in [x.lower() for x in names]:
            names.append(n)
    return names


class PvZ:
    def __init__(self):
        self.pm = None
        self.proc_name = None
        self._autosun_orig = None
        self._modern = None
        self._modern_error = None
        self._modern_speed_original = None
        self._modern_patch_states = {}
        self.image_base = 0
        self.image_timestamp = None
        self._tangle_fixed = False
        self._upgrade_free = False
        # 缩短发射间隔: {(植物下标, 种类): 原始 mLaunchRate}
        self._rate_saved = {}
        self._pj_track = {}
        # 免阳光: {植物定义下标: 原始阳光价格}
        self._cost_saved = {}
        # 临时借行: {(植物下标, 种类): (下标, 种类, 原行)}
        self._row_swap = {}
        # 强制开火节流: {(植物下标, 种类): 下次允许开火的时间}
        self._auto_fire_at = {}

    def game_addr(self, preferred_absolute):
        if not self.image_base:
            raise RuntimeError("尚未验证游戏模块基址")
        return self.image_base + (int(preferred_absolute) - IMAGE_BASE_PREFERRED)

    def _identify_module(self, pm, process_name):
        try:
            import pymem.process
            mod = pymem.process.module_from_name(pm.process_handle, process_name)
            if not mod:
                return None
            base = int(mod.lpBaseOfDll)
            head = pm.read_bytes(base, 0x1000)
            pe_off = struct.unpack_from("<I", head, 0x3C)[0]
            if head[pe_off:pe_off + 4] != b"PE\x00\x00":
                return None
            machine = struct.unpack_from("<H", head, pe_off + 4)[0]
            stamp = struct.unpack_from("<I", head, pe_off + 8)[0]
            if machine != 0x14C:
                print("[进程跳过] %s 不是 32 位 x86 游戏模块。" % process_name)
                return None
            if stamp != EXPECTED_PE_TIMESTAMP:
                print("[进程跳过] %s PE 时间戳不匹配：0x%08X（需要 0x%08X）。" %
                      (process_name, stamp, EXPECTED_PE_TIMESTAMP))
                return None
            return base, stamp
        except Exception as exc:
            print("[进程校验失败] %s: %s" % (process_name, exc))
            return None

    def modern(self, remote=False):
        if self._modern is not None and not getattr(self._modern, "closed", False):
            if remote and not getattr(self._modern, "remote", False):
                self.close_modern()
            else:
                return self._modern
        try:
            import pvztools
            game = pvztools.attach(pid=self.pid, write=True, remote=remote)
            if game.version != "goty_1_2_0_1096_en":
                version = game.version
                game.close()
                raise RuntimeError("检测到 %s；新功能只允许 Steam GOTY 1.2.0.1096 英文版" % version)
            if game.capability not in ("FULL", "READ_WRITE"):
                capability = game.capability
                game.close()
                raise RuntimeError("当前构建能力等级为 %s，拒绝执行修改" % capability)
            self._modern = game
            try:
                self._modern_speed_original = int(game.cheats.frame_duration)
            except Exception:
                self._modern_speed_original = 10
            for patch_key, patch_on in list(self._modern_patch_states.items()):
                if patch_on:
                    try:
                        game._patches.enable(patch_key)
                    except Exception:
                        pass
            self._modern_error = None
            return game
        except Exception as exc:
            self._modern_error = str(exc)
            raise RuntimeError("高级功能初始化失败：%s。请安装/更新 pvztools：python -m pip install -U pvztools" % exc)

    def close_modern(self, restore_patches=False):
        game, self._modern = self._modern, None
        if game is not None:
            try:
                if self._modern_speed_original is not None:
                    game.cheats.frame_duration = self._modern_speed_original
            except Exception:
                pass
            try:
                if restore_patches:
                    for patch_key, patch_on in list(self._modern_patch_states.items()):
                        if not patch_on:
                            continue
                        try:
                            game._patches.disable(patch_key)
                        except Exception:
                            pass
                        self._modern_patch_states[patch_key] = False
                    self._restore_raw_patches()
                else:
                    game.keep_patches()
            except Exception:
                pass
            try:
                game.close()
            except Exception:
                pass

    def set_verified_patch(self, name, enabled):
        game = self.modern(remote=False)
        key = game._patches.resolve(name)
        if enabled:
            game._patches.enable(key)
        else:
            game._patches.disable(key)
        self._modern_patch_states[key] = bool(enabled)
        return True

    def _patch_bytes_checked(self, preferred_absolute, orig, new, enabled):
        if not self.pm or not self.image_base:
            return False
        addr = self.game_addr(preferred_absolute)
        cur = self._read(addr, len(orig))
        want = new if enabled else orig
        if cur == want:
            return True
        if cur != (orig if enabled else new):
            return False
        return self.write_bytes(addr, want)

    def _restore_raw_patches(self):
        if self._tangle_fixed:
            self._patch_bytes_checked(TANGLE_KELP_FIX_ADDR, TANGLE_KELP_FIX_ORIG,
                                      TANGLE_KELP_FIX_ON, False)
            self._tangle_fixed = False
        if self._upgrade_free:
            self.set_unlimited_cards(False)

    def set_tangle_kelp_fix(self, enabled=True):
        ok = self._patch_bytes_checked(TANGLE_KELP_FIX_ADDR, TANGLE_KELP_FIX_ORIG,
                                       TANGLE_KELP_FIX_ON, enabled)
        self._tangle_fixed = bool(ok and enabled)
        return ok

    def set_unlimited_cards(self, enabled=True):
        """紫卡去前置: 不再要求"先种基础植物", 但地形/一格一株/升级替换规则保持原样。

        改 0x421390(卡片可用)、0x41197A(空格子可种), 香蒲的水格校验保留;
        玉米炮(占两格)的"两格都要空"改由 COB_CHECK_STUB 自己判(0x411996 的 call),
        关掉时顺手还原老版本可能残留的危险补丁。
        """
        if not enabled:
            # 先断开 call 再把代码洞清回 0, 免得还有线程跳进半截桩
            self._patch_bytes_checked(COB_CHECK_CALL_ADDR, COB_CHECK_CALL_ON,
                                      COB_CHECK_CALL_ORIG, True)
            self._patch_bytes_checked(COB_CHECK_STUB_ADDR, COB_CHECK_STUB,
                                      COB_CHECK_STUB_ORIG, True)
            self._patch_bytes_checked(UPGRADE_BASE_ADDR, UPGRADE_BASE_ON,
                                      UPGRADE_BASE_ORIG, True)
            self._patch_bytes_checked(CANPLANT_BASE_ADDR, CANPLANT_BASE_ON,
                                      CANPLANT_BASE_ORIG, True)
            self._patch_bytes_checked(CANPLANT_COB_ADDR, CANPLANT_COB_ON,
                                      CANPLANT_COB_ORIG, True)
        ok_stub = self._patch_bytes_checked(COB_CHECK_STUB_ADDR, COB_CHECK_STUB_ORIG,
                                            COB_CHECK_STUB, enabled)
        ok_cob = self._patch_bytes_checked(COB_CHECK_CALL_ADDR, COB_CHECK_CALL_ORIG,
                                           COB_CHECK_CALL_ON, enabled)
        ok1 = self._patch_bytes_checked(UPGRADE_FREE_ADDR, UPGRADE_FREE_ORIG,
                                        UPGRADE_FREE_ON, enabled)
        ok2 = self._patch_bytes_checked(CANPLANT_UPGRADE_ADDR, CANPLANT_UPGRADE_ORIG,
                                        CANPLANT_UPGRADE_ON, enabled)
        self._upgrade_free = bool(enabled and (ok1 or ok2 or ok_cob or ok_stub))
        return bool(ok1 and ok2)

    def set_plant_invincible(self, enabled=True):
        """植物无敌: 用补丁组把"被啃 / 爆炸 / 投掷 / 子弹 / 巨人压扁 / 地刺"等
        伤害与秒杀路径全部拦掉(植物不会死, 不只是把血量堆高)。

        对应补丁 plant_invincible 的 9 个站点, 其中 plant_immune_squish 把
        Plant::Squish 直接改成 ret 4 —— 巨人僵尸/冰车"一锤/一碾"秒植物的路径。
        """
        self.set_verified_patch("plant_invincible", bool(enabled))
        return True

    def restore_plant_rows(self):
        """把借出去的行走还原回来(只在植物种类还对得上时才写)。"""
        if not self._row_swap or not self.pm:
            self._row_swap.clear()
            return
        st = self.state()
        pptr = (st.get("plant_ptr") or 0) if st else 0
        if not pptr:
            self._row_swap.clear()
            return
        for idx, ptype, row in self._row_swap.values():
            off = pptr + idx * PLANT_STRIDE
            if self.read_i32(off + P_TYPE) == ptype:
                self._write_i32(off + P_ROW, row)
        self._row_swap.clear()

    def reduce_shoot_interval(self, factor=None):
        """缩短发射间隔: 把射手的 mLaunchRate(+0x5C) 压缩成原来的 factor 倍。

        开火时游戏会把 mLaunchCounter 重装填为 mLaunchRate - rand(15)，计数器减到 0
        就出弹，所以直接改小 mLaunchRate 就是真·缩短间隔(不额外塞子弹)。
        但开火判定每帧都跑、并不等攻击动画播完，而每次开火都会重设攻击动画
        (mShootingCounter +0x90)，所以 rate 不能低于该植物的攻击动画长度，
        否则动画会被反复打断重播(抽搐且不出弹)。各植物下限见 SHOOTER_MIN_RATE。
        """
        factor = SHOOT_INTERVAL_FACTOR if factor is None else float(factor)
        st = self.state()
        pptr = (st.get("plant_ptr") or 0) if st else 0
        if not pptr:
            return 0
        n = 0
        for p in self.plants():
            ptype = p["type"]
            if ptype not in SHOOTER_TYPES:
                continue
            off = pptr + p["index"] * PLANT_STRIDE
            key = (p["index"], ptype)
            cur = self.read_i32(off + P_LAUNCH_RATE)
            if key not in self._rate_saved:
                if cur <= 0:
                    continue  # 刚种下那一帧还没初始化, 下一轮再接管
                self._rate_saved[key] = cur
            original = self._rate_saved[key]
            floor = SHOOTER_MIN_RATE.get(ptype, DEFAULT_MIN_RATE)
            target = min(original, max(floor, int(round(original * factor))))
            target = max(1, target)
            if cur != target:
                self._write_i32(off + P_LAUNCH_RATE, target)
            n += 1
        return n

    def restore_shoot_interval(self):
        """把 mLaunchRate 全部恢复成原始值。"""
        st = self.state()
        pptr = (st.get("plant_ptr") or 0) if st else 0
        if pptr:
            live = {(p["index"], p["type"]) for p in self.plants()}
            for (idx, ptype), rate in list(self._rate_saved.items()):
                if (idx, ptype) not in live:
                    continue
                self._write_i32(pptr + idx * PLANT_STRIDE + P_LAUNCH_RATE, rate)
        self._rate_saved.clear()

    def auto_fire_shooters(self):
        """让射手"像香蒲一样"打全场。

        原版开火逻辑(0x465BE0)只在 mLaunchCounter(+0x58) 归零时才开火，而且
        开火的行直接取植物自己的 mRow(+0x1C) —— 本行没有僵尸时植物永远不开火，
        子弹追踪也就无从谈起。这里在植物"空闲(+0x48==1)"时把它的行临时改成
        目标行、并把计数器清零，让游戏自己按目标行出弹；下一轮再把行还回去。
        """
        self.restore_plant_rows()
        st = self.state()
        pptr = (st.get("plant_ptr") or 0) if st else 0
        if not pptr:
            return 0
        zombies = [z for z in self.zombies() if z["hp"] > 0 and not z["dead"]]
        # 只把"现在真能打中"的僵尸算作目标/借行依据: 潜水僵尸沉在水里时
        # (类型 11 且 +0x51 == 0)哪怕就在本行前方也打不中, 不能因为它在本行就
        # 不借行, 否则射手一直在做无效输出。
        hittable = [z for z in zombies if zombie_hittable(z)]
        if hittable:
            zombies = hittable
        if not zombies:
            return 0
        by_row = {}
        for z in zombies:
            by_row.setdefault(z["row"], []).append(z)

        now = time.time()
        fired = 0
        live = set()
        for p in self.plants():
            ptype = p["type"]
            if ptype not in SHOOTER_TYPES:
                continue
            key = (p["index"], ptype)
            live.add(key)
            own = by_row.get(p["row"]) or ()
            if any(z["x"] + 40 >= p["x"] for z in own):
                continue  # 本行前方已有僵尸, 交给游戏自己开火
            off = pptr + p["index"] * PLANT_STRIDE
            if self.read_u8(off + P_SLEEP):
                continue  # 睡着的蘑菇不替它开火
            if self.read_i32(off + P_ANIM_STATE) != 1:
                continue  # 正在播攻击动画, 等它播完再借行
            rate = self.read_i32(off + P_LAUNCH_RATE)
            interval = max(0.12, (rate if rate > 0 else 150) / 100.0)
            if now < self._auto_fire_at.get(key, 0.0):
                continue
            target = min(
                zombies,
                key=lambda z: abs(z["x"] - p["x"]) + abs(z["row"] - p["row"]) * 120.0,
            )
            self._row_swap[key] = (p["index"], ptype, p["row"])
            self._write_i32(off + P_ROW, int(target["row"]))
            self._write_i32(off + P_LAUNCH_COUNTER, 0)
            self._auto_fire_at[key] = now + interval
            fired += 1
        for key in [k for k in self._auto_fire_at if k not in live]:
            self._auto_fire_at.pop(key, None)
        return fired

    def set_free_planting(self, enabled=True):
        """免阳光种植: 只把植物价格表里的阳光价格清零(其余一概不动)。

        gPlantDefs 每项 0x24 字节、偏移 0 是价格。清零后卡片显示 0 阳光、种植不扣阳光；
        刷新冷却 / 紫卡前置走的是别的代码路径, 不受这里影响。
        """
        addr = self.game_addr(PLANT_DEF_TABLE)
        n = 0
        for i in range(PLANT_DEF_COUNT):
            off = addr + i * PLANT_DEF_STRIDE
            cur = self.read_i32(off)
            if enabled:
                if i not in self._cost_saved:
                    self._cost_saved[i] = cur
                if cur != 0:
                    self._write_i32(off, 0)
            else:
                orig = self._cost_saved.get(i)
                if orig and cur != orig:
                    self._write_i32(off, orig)
            n += 1
        if not enabled:
            self._cost_saved.clear()
        return n

    def restore_free_planting(self):
        if self._cost_saved and self.pm:
            self.set_free_planting(False)

    def set_no_cooldown(self):
        game = self.modern(remote=False)
        game.cheats.no_cooldown = True
        return len(game.seeds)

    def set_game_speed(self, multiplier):
        game = self.modern(remote=False)
        game.cheats.speed = float(multiplier)
        return game.cheats.speed

    def summon_zombie(self, zombie_type, row, col):
        game = self.modern(remote=True)
        game.actions.put_zombie(int(row), int(col), zombie_type)
        return True

    def plant_at(self, plant_type, row, col):
        game = self.modern(remote=True)
        return game.plant(plant_type, int(row), int(col))

    def move_plant(self, old_row, old_col, new_row, new_col):
        game = self.modern(remote=True)
        old_row, old_col, new_row, new_col = map(int, (old_row, old_col, new_row, new_col))
        if not all(1 <= v <= 6 for v in (old_row, new_row)) or not all(1 <= v <= 9 for v in (old_col, new_col)):
            raise ValueError("行列坐标超出棋盘范围")
        if (old_row, old_col) == (new_row, new_col):
            raise ValueError("原位置与目标位置相同")
        plants = list(game.plants)
        source = [p for p in plants if p.row == old_row - 1 and p.col == old_col - 1]
        target = [p for p in plants if p.row == new_row - 1 and p.col == new_col - 1]
        if len(source) != 1:
            raise RuntimeError("源格必须恰好只有一株植物；叠层植物暂不移动")
        if target:
            raise RuntimeError("目标格已有植物，请先清空目标格")
        plant_type = source[0].type
        old_hp = getattr(source[0], "hp", None)
        try:
            game.shovel(old_row, old_col, layer="all")
            game.plant(plant_type, new_row, new_col)
            after = self.plants()
            moved = [p for p in after
                     if p["row"] == new_row - 1 and p["col"] == new_col - 1
                     and p["type"] == int(plant_type)]
            if len(moved) != 1:
                raise RuntimeError("游戏没有在目标格生成唯一的植物对象")
            if old_hp is not None:
                pptr = (self.state() or {}).get("plant_ptr") or 0
                if pptr:
                    self._write_i32(pptr + moved[0]["index"] * PLANT_STRIDE + P_HP,
                                    int(old_hp))
            return moved[0]["index"]
        except Exception as exc:
            current = self.plants()
            source_still = any(p["row"] == old_row - 1 and p["col"] == old_col - 1
                               for p in current)
            if not source_still:
                try:
                    game.plant(plant_type, old_row, old_col)
                except Exception:
                    pass
            raise RuntimeError("移动失败，已尝试回滚原位置：%s" % exc)

    def attach(self):
        self.close_modern()
        old_pm = self.pm
        self.pm = None
        self.proc_name = None
        self.image_base = 0
        self.image_timestamp = None
        self._autosun_orig = None
        if old_pm:
            try:
                old_pm.close_process()
            except Exception:
                pass
        for name in _process_candidates():
            pm = None
            try:
                pm = pymem.Pymem(name)
                identity = self._identify_module(pm, name)
                if not identity:
                    try:
                        pm.close_process()
                    except Exception:
                        pass
                    continue
                base, stamp = identity
                self.pm = pm
                self.proc_name = name
                self.image_base = base
                self.image_timestamp = stamp
                if self.read_u32(self.game_addr(LWN_ADDR)):
                    try:
                        self.modern(remote=False)
                    except Exception as exc:
                        self._modern_error = str(exc)
                    print("[已验证] %s PID=%s base=0x%X stamp=0x%08X" %
                          (name, self.pid, base, stamp))
                    return True
                self.pm = None
                self.proc_name = None
                self.image_base = 0
                self.image_timestamp = None
                try:
                    pm.close_process()
                except Exception:
                    pass
            except Exception:
                if pm:
                    try:
                        pm.close_process()
                    except Exception:
                        pass
                self.pm = None
                self.proc_name = None
                self.image_base = 0
                self.image_timestamp = None
        return False

    @property
    def pid(self):
        return self.pm.process_id if self.pm else None

    def _read(self, addr, size):
        if not self.pm:
            return None
        try:
            return self.pm.read_bytes(addr, size)
        except Exception:
            return None

    def read_u32(self, addr):
        b = self._read(addr, 4)
        return struct.unpack("<I", b)[0] if b else 0

    def read_i32(self, addr):
        b = self._read(addr, 4)
        return struct.unpack("<i", b)[0] if b else 0

    def read_u8(self, addr):
        b = self._read(addr, 1)
        return b[0] if b else None

    def _write_i32(self, addr, value):
        if not self.pm:
            return False
        try:
            self.pm.write_bytes(addr, struct.pack("<i", value), 4)
            return True
        except Exception:
            return False

    def _write_i64(self, addr, value):
        if not self.pm:
            return False
        try:
            self.pm.write_bytes(addr, struct.pack("<q", value), 8)
            return True
        except Exception:
            return False

    def _write_f32(self, addr, value):
        if not self.pm:
            return False
        try:
            self.pm.write_bytes(addr, struct.pack("<f", float(value)), 4)
            return True
        except Exception:
            return False

    def write_u8(self, addr, value):
        if not self.pm:
            return False
        try:
            self.pm.write_bytes(addr, bytes([value & 0xFF]), 1)
            return True
        except Exception:
            return False

    def write_bytes(self, addr, data):
        if not self.pm:
            return False
        try:
            self.pm.write_bytes(addr, data, len(data))
            return True
        except Exception:
            return False

    def state(self):
        lawn = self.read_u32(self.game_addr(LWN_ADDR))
        if not lawn:
            return None
        board = self.read_u32(lawn + OFF_BOARD)
        st = {
            "lawn": lawn,
            "board": board,
            "game_ui": self.read_i32(lawn + OFF_GAME_UI),
            "game_mode": self.read_i32(lawn + OFF_GAME_MODE),
        }
        if board:
            st["scene"] = self.read_i32(board + OFF_SCENE)
            st["sun"] = self.read_i32(board + OFF_SUN)
            st["zombie_max"] = self.read_i32(board + OFF_ZOMBIE_MAX)
            st["zombie_ptr"] = self.read_u32(board + OFF_ZOMBIE_ARRAY)
            st["plant_max"] = self.read_i32(board + OFF_PLANT_MAX)
            st["plant_ptr"] = self.read_u32(board + OFF_PLANT_ARRAY)
        return st

    def player_info(self):
        lawn = self.read_u32(self.game_addr(LWN_ADDR))
        if not lawn:
            return 0
        return self.read_u32(lawn + OFF_USER_DATA)

    def get_adventure_level(self):
        info = self.player_info()
        if not info:
            return None
        return self.read_i32(info + ADVENTURE_LEVEL_OFF)

    def set_adventure_level(self, level):
        info = self.player_info()
        if not info:
            return False
        return self._write_i32(info + ADVENTURE_LEVEL_OFF, int(level))

    def garden_pots(self, now=None):
        info = self.player_info()
        if not info:
            return None
        n = self.read_i32(info + UD_NUM_POTTED)
        if n < 0 or n > MAX_POTTED_PLANTS:
            return None
        if n == 0:
            return []
        data = self._read(info + UD_POTTED, n * POT_STRIDE)
        if not data or len(data) < n * POT_STRIDE:
            return None
        now = int(now if now is not None else time.time())
        out = []
        for i in range(n):
            base = i * POT_STRIDE
            (seed, garden, age, times_fed, feedings, need_field,
             last_watered, last_fulfilled, last_fert) = _pot_unpack(data, base)
            if seed < 0 or seed >= len(PLANT_NAMES) or garden < 0 or garden > 3:
                continue
            need = pot_need(seed, garden, age, times_fed, feedings, need_field,
                            last_watered, last_fulfilled, last_fert, now)
            out.append({
                "index": i, "seed": seed, "name": PLANT_NAMES[seed],
                "garden": garden, "garden_name": GARDEN_NAMES[garden],
                "age": age, "age_name": AGE_NAMES[age] if 0 <= age <= 3 else str(age),
                "times_fed": times_fed, "feedings": feedings,
                "need": need, "need_name": NEED_NAMES.get(need, str(need)),
            })
        return out

    def garden_summary(self, now=None):
        pots = self.garden_pots(now)
        if pots is None:
            return None
        summ = {"total": len(pots), "water": 0, "fertilizer": 0, "bug": 0, "music": 0}
        for p in pots:
            need = p["need"]
            if need == NEED_WATER:
                summ["water"] += 1
            elif need == NEED_FERTILIZER:
                summ["fertilizer"] += 1
            elif need == NEED_BUGSPRAY:
                summ["bug"] += 1
            elif need == NEED_PHONOGRAPH:
                summ["music"] += 1
        return summ

    def care_garden(self, now=None):
        info = self.player_info()
        if not info:
            return None
        n = self.read_i32(info + UD_NUM_POTTED)
        if n < 0 or n > MAX_POTTED_PLANTS:
            return None
        now = int(now if now is not None else time.time())
        stat = {"total": 0, "plants": 0, "water": 0, "fertilize": 0, "bug": 0, "music": 0}
        for i in range(n):
            base = info + UD_POTTED + i * POT_STRIDE
            raw = self._read(base, POT_STRIDE)
            if not raw or len(raw) < POT_STRIDE:
                break
            (seed, garden, age, times_fed, feedings, need_field,
             last_watered, last_fulfilled, last_fert) = _pot_unpack(raw, 0)
            if seed < 0 or seed >= len(PLANT_NAMES) or garden < 0 or garden > 3:
                continue
            stat["total"] += 1
            if pot_need(seed, garden, age, times_fed, feedings, need_field,
                        last_watered, last_fulfilled, last_fert, now) == NEED_NONE:
                continue
            stat["plants"] += 1
            watered = fertilized = bugdone = musicdone = 0
            for _ in range(64):
                need = pot_need(seed, garden, age, times_fed, feedings, need_field,
                                last_watered, last_fulfilled, last_fert, now)
                if need == NEED_WATER:
                    times_fed += 1
                    watered += 1
                    if age == AGE_FULL and need_field == NEED_NONE:
                        need_field = random.choice((NEED_BUGSPRAY, NEED_PHONOGRAPH))
                    last_watered = now - 16
                elif need == NEED_FERTILIZER:
                    last_fert = now
                    age = min(AGE_FULL, age + 1)
                    need_field = NEED_NONE
                    times_fed = 0
                    fertilized += 1
                    break
                elif need == NEED_BUGSPRAY:
                    last_fulfilled = now
                    need_field = NEED_NONE
                    times_fed = 0
                    bugdone += 1
                    break
                elif need == NEED_PHONOGRAPH:
                    last_fulfilled = now
                    need_field = NEED_NONE
                    times_fed = 0
                    musicdone += 1
                    break
                else:
                    break
            if watered:
                last_watered = now
            self._write_i64(base + POT_LAST_WATERED, last_watered)
            self._write_i32(base + POT_AGE, age)
            self._write_i32(base + POT_TIMES_FED, times_fed)
            self._write_i32(base + POT_NEED, need_field)
            if fertilized:
                self._write_i64(base + POT_LAST_FERTILIZED, last_fert)
            if bugdone or musicdone:
                self._write_i64(base + POT_LAST_FULFILLED, last_fulfilled)
            stat["water"] += watered
            stat["fertilize"] += fertilized
            stat["bug"] += bugdone
            stat["music"] += musicdone
        return stat

    def garden_stock(self):
        """读花园消耗品库存(件)和金币; 读不到存档返回 None。"""
        info = self.player_info()
        if not info:
            return None
        stock = {"coins": self.read_i32(info + COINS_OFF) * COINS_UNIT}
        for key, off, _label, _price, _target in GARDEN_ITEMS:
            if key == "phonograph":
                stock[key] = 1 if self.read_i32(info + off) > 0 else 0
            else:
                stock[key] = max(0, self.read_i32(info + off) - PURCHASE_COUNT_OFFSET)
        return stock

    def buy_garden_items(self, plan):
        """按商店单价结账: 只补 plan 里缺的数量, 金币一次性扣除。

        写入方式和商品购买一致(库存字段 = 1000 + 数量, 金币字段减去总价)；
        任何一步写失败就回滚成原值, 不会出现"扣了钱没加到货"。
        """
        info = self.player_info()
        stock = self.garden_stock()
        if not info or stock is None:
            return {"ok": False, "reason": "nostock"}
        offsets = {k: off for k, off, _l, _p, _t in GARDEN_ITEMS}
        prices = {k: price for k, _o, _l, price, _t in GARDEN_ITEMS}
        cost = sum(prices[k] * int(n) for k, n in plan.items())
        if cost <= 0:
            return {"ok": False, "reason": "nothing"}
        coins = int(stock["coins"])
        if coins < cost:
            return {"ok": False, "reason": "poor", "cost": cost, "coins": coins}

        saved = {k: self.read_i32(info + offsets[k]) for k in plan}

        def rollback():
            for key, val in saved.items():
                self._write_i32(info + offsets[key], val)

        for key, need in plan.items():
            if key == "phonograph":
                val = 1
            else:
                val = PURCHASE_COUNT_OFFSET + int(stock[key]) + int(need)
            if not self._write_i32(info + offsets[key], val):
                rollback()
                return {"ok": False, "reason": "write"}
        if not self._write_i32(info + COINS_OFF, (coins - cost) // COINS_UNIT):
            rollback()
            return {"ok": False, "reason": "write"}
        return {"ok": True, "cost": cost, "coins": coins - cost}

    def zombies(self, include_dying=False):
        st = self.state()
        if not st or not st.get("board"):
            return []
        zptr = st.get("zombie_ptr") or 0
        zmax = st.get("zombie_max") or 0
        if not zptr or zmax <= 0 or zmax > 1000:
            return []
        data = self._read(zptr, zmax * ZOMBIE_STRIDE)
        if not data:
            return []
        out = []
        for i in range(zmax):
            base = i * ZOMBIE_STRIDE
            if len(data) < base + ZOMBIE_STRIDE:
                break
            dead = data[base + Z_DEAD]
            b_ba = data[base + Z_BA]
            row = struct.unpack_from("<i", data, base + Z_ROW)[0]
            ztype = struct.unpack_from("<i", data, base + Z_TYPE)[0]
            phase = struct.unpack_from("<i", data, base + Z_PHASE)[0]
            x, y = struct.unpack_from("<ff", data, base + Z_X)
            hp = struct.unpack_from("<i", data, base + Z_BODY_HP)[0]
            hp_max = struct.unpack_from("<i", data, base + Z_BODY_MAX)[0]
            helm = struct.unpack_from("<i", data, base + Z_HELM_HP)[0]
            shield = struct.unpack_from("<i", data, base + Z_SHIELD_HP)[0]
            # 自定义/改版僵尸的种类编号会超出原版表, 这里不再丢弃, 用"自定僵尸#N"兜底
            if ztype < 0 or ztype > 200 or row < 0 or row > 5:
                continue
            if x < -300 or x > 1100 or y < 0 or y > 700 or phase < 0 or phase > 200:
                continue
            ba_zero = b_ba == 0 and (not HIDE_ON_BA_ONLY_ON_FIELD or x < 900)
            if ztype >= len(ZOMBIE_NAMES):
                # 自定义僵尸的动画编号不一定沿用原版那套, 不能拿它判定死亡
                ba_zero = False
            is_dying = (
                bool(dead)
                or (HIDE_ON_BODY_HP_LE_ZERO and hp <= 0)
                or (FILTER_BY_PHASE and phase in DEAD_PHASES)
                or (HIDE_ON_BA_ZERO and ba_zero)
            )
            if is_dying and not include_dying:
                continue
            out.append({
                "index": i, "row": row, "type": ztype,
                "name": (ZOMBIE_NAMES[ztype] if ztype < len(ZOMBIE_NAMES)
                         else "自定僵尸#%d" % ztype), "phase": phase,
                "x": x, "y": y, "hp": hp, "hp_max": hp_max, "helm": helm, "shield": shield,
                "dead": dead, "ba": b_ba, "dying": is_dying,
                "mask": data[base + Z_MASK],
                "in_pool": data[base + Z_IN_POOL],
                "surfaced": data[base + Z_SURFACED],
            })
        out.sort(key=lambda z: (z["row"], -z["x"]))
        return out

    def plants(self):
        st = self.state()
        if not st or not st.get("board"):
            return []
        pptr = st.get("plant_ptr") or 0
        pmax = st.get("plant_max") or 0
        if not pptr or pmax <= 0 or pmax > 200:
            return []
        data = self._read(pptr, pmax * PLANT_STRIDE)
        if not data:
            return []
        out = []
        for i in range(pmax):
            base = i * PLANT_STRIDE
            if len(data) < base + PLANT_STRIDE:
                break
            typ = struct.unpack_from("<i", data, base + P_TYPE)[0]
            row = struct.unpack_from("<i", data, base + P_ROW)[0]
            col = struct.unpack_from("<i", data, base + P_COL)[0]
            hp, max_hp = struct.unpack_from("<ii", data, base + P_HP)
            if typ < 0 or typ >= len(PLANT_NAMES) or row < 0 or row > 5 or col < 0 or col > 8:
                continue
            if hp <= 0 or max_hp <= 0 or hp > 100000 or max_hp > 100000:
                continue
            x, y = struct.unpack_from("<ii", data, base + P_X)
            out.append({
                "index": i, "row": row, "col": col, "type": typ,
                "name": PLANT_NAMES[typ], "x": x, "y": y,
                "hp": hp, "max_hp": max_hp,
            })
        out.sort(key=lambda p: (p["row"], p["col"]))
        return out

    def set_sun(self, value=SUN_TARGET):
        st = self.state()
        board = st.get("board") if st else 0
        if not board:
            return None
        if not self._write_i32(board + OFF_SUN, value):
            return None
        return self.read_i32(board + OFF_SUN)

    def weaken_zombies(self):
        st = self.state()
        board = st.get("board") if st else 0
        if not board:
            return 0
        zptr = st.get("zombie_ptr") or 0
        if not zptr:
            return 0
        n = 0
        for z in self.zombies():
            off = zptr + z["index"] * ZOMBIE_STRIDE
            if self._write_i32(off + Z_BODY_HP, 1):
                self._write_i32(off + Z_HELM_HP, 0)
                self._write_i32(off + Z_SHIELD_HP, 0)
                self._write_i32(off + Z_HELM_MAX, 0)
                self._write_i32(off + Z_SHIELD_MAX, 0)
                n += 1
        return n

    def heal_plants(self, invincible=False):
        st = self.state()
        board = st.get("board") if st else 0
        if not board:
            return 0
        pptr = st.get("plant_ptr") or 0
        if not pptr:
            return 0
        n = 0
        for p in self.plants():
            off = pptr + p["index"] * PLANT_STRIDE
            target = PLANT_INVINCIBLE_HP if invincible else p["max_hp"]
            if self._write_i32(off + P_HP, target):
                if invincible:
                    self._write_i32(off + P_MAX_HP, PLANT_INVINCIBLE_HP)
                n += 1
        return n

    def set_auto_collect(self, enabled):
        cur = self.read_u8(self.game_addr(AUTO_COLLECT_ADDR))
        if cur is None:
            return None
        if self._autosun_orig is None and cur in (AUTO_COLLECT_OFF, AUTO_COLLECT_ON):
            self._autosun_orig = cur
        want = AUTO_COLLECT_ON if enabled else AUTO_COLLECT_OFF
        if cur == want:
            return True
        if cur not in (AUTO_COLLECT_OFF, AUTO_COLLECT_ON):
            return False
        return self.write_u8(self.game_addr(AUTO_COLLECT_ADDR), want)

    def restore_auto_collect(self):
        if self._autosun_orig is not None and self.pm:
            self.write_u8(self.game_addr(AUTO_COLLECT_ADDR), self._autosun_orig)
        self._autosun_orig = None

    def freeze_zombies(self, seconds=9999):
        zptr = (self.state() or {}).get("zombie_ptr") or 0
        if not zptr:
            return 0
        n = 0
        for z in self.zombies():
            off = zptr + z["index"] * ZOMBIE_STRIDE
            if self._write_i32(off + Z_FREEZE, seconds):
                n += 1
        return n

    def slow_zombies(self, seconds=9999):
        zptr = (self.state() or {}).get("zombie_ptr") or 0
        if not zptr:
            return 0
        n = 0
        for z in self.zombies():
            off = zptr + z["index"] * ZOMBIE_STRIDE
            if self._write_i32(off + Z_CHILL, seconds):
                n += 1
        return n

    def hypnotize_all_zombies(self):
        zptr = (self.state() or {}).get("zombie_ptr") or 0
        if not zptr:
            return 0
        n = 0
        for z in self.zombies():
            off = zptr + z["index"] * ZOMBIE_STRIDE
            if self._write_i32(off + Z_HYPNOTIZED, 65537):
                n += 1
        return n

    def one_hit_kill_all(self):
        zptr = (self.state() or {}).get("zombie_ptr") or 0
        if not zptr:
            return 0
        n = 0
        for z in self.zombies():
            off = zptr + z["index"] * ZOMBIE_STRIDE
            if self._write_i32(off + Z_PHASE, 3):
                n += 1
        return n

    def _call_set_plant_sleeping(self, plant_ptr, asleep=False):
        if not self.pm or not self.image_base:
            raise RuntimeError("游戏进程尚未通过 GOTY PE 校验")
        if not (0 < int(plant_ptr) <= 0xFFFFFFFF):
            raise RuntimeError("植物对象指针无效")
        fn = self.image_base + (0x464B70 - IMAGE_BASE_PREFERRED)
        if fn > 0xFFFFFFFF:
            raise RuntimeError("游戏函数地址超出 x86 范围")

        code = (b"\x6A" + bytes([1 if asleep else 0]) +
                b"\xBF" + struct.pack("<I", int(plant_ptr)) +
                b"\xB8" + struct.pack("<I", int(fn)) +
                b"\xFF\xD0\xC2\x04\x00")
        k32 = ctypes.WinDLL("kernel32", use_last_error=True)
        hproc = ctypes.c_void_p(int(self.pm.process_handle))
        k32.VirtualAllocEx.restype = ctypes.c_void_p
        k32.VirtualAllocEx.argtypes = [ctypes.c_void_p, ctypes.c_void_p,
                                       ctypes.c_size_t, ctypes.c_ulong, ctypes.c_ulong]
        k32.WriteProcessMemory.argtypes = [ctypes.c_void_p, ctypes.c_void_p,
                                           ctypes.c_void_p, ctypes.c_size_t,
                                           ctypes.POINTER(ctypes.c_size_t)]
        k32.CreateRemoteThread.restype = ctypes.c_void_p
        k32.CreateRemoteThread.argtypes = [ctypes.c_void_p, ctypes.c_void_p,
                                           ctypes.c_size_t, ctypes.c_void_p,
                                           ctypes.c_void_p, ctypes.c_ulong,
                                           ctypes.POINTER(ctypes.c_ulong)]
        k32.WaitForSingleObject.argtypes = [ctypes.c_void_p, ctypes.c_ulong]
        k32.GetExitCodeThread.argtypes = [ctypes.c_void_p, ctypes.POINTER(ctypes.c_ulong)]
        k32.CloseHandle.argtypes = [ctypes.c_void_p]
        k32.VirtualFreeEx.argtypes = [ctypes.c_void_p, ctypes.c_void_p,
                                      ctypes.c_size_t, ctypes.c_ulong]

        remote = k32.VirtualAllocEx(hproc, None, len(code), 0x3000, 0x40)
        if not remote:
            raise ctypes.WinError(ctypes.get_last_error())
        thread = None
        try:
            buf = ctypes.create_string_buffer(code)
            written = ctypes.c_size_t(0)
            if not k32.WriteProcessMemory(hproc, remote, buf, len(code),
                                          ctypes.byref(written)) or written.value != len(code):
                raise ctypes.WinError(ctypes.get_last_error())
            tid = ctypes.c_ulong(0)
            thread = k32.CreateRemoteThread(hproc, None, 0, remote, None, 0,
                                            ctypes.byref(tid))
            if not thread:
                raise ctypes.WinError(ctypes.get_last_error())
            wait_rc = k32.WaitForSingleObject(thread, 5000)
            if wait_rc != 0:
                raise RuntimeError("调用游戏原生睡眠函数超时")
            exit_code = ctypes.c_ulong(0)
            if not k32.GetExitCodeThread(thread, ctypes.byref(exit_code)):
                raise ctypes.WinError(ctypes.get_last_error())
            return True
        finally:
            if thread:
                k32.CloseHandle(thread)
            k32.VirtualFreeEx(hproc, remote, 0, 0x8000)

    def wake_mushrooms(self):
        st = self.state()
        board = st.get("board") if st else 0
        pptr = st.get("plant_ptr") or 0 if st else 0
        if not board or not pptr:
            return 0
        n = 0
        errors = []
        for p in self.plants():
            if p["type"] not in MUSHROOM_SEEDS:
                continue
            off = pptr + p["index"] * PLANT_STRIDE
            asleep = self.read_u8(off + P_SLEEP)
            if asleep is None:
                continue
            sleep_anim = self.read_i32(off + P_SLEEP_ANIM)
            if not asleep and not sleep_anim:
                continue
            try:
                if not asleep:
                    self.write_u8(off + P_SLEEP, 1)
                self._call_set_plant_sleeping(off, False)
                n += 1
            except Exception as exc:
                errors.append(str(exc))
        if errors and not n:
            raise RuntimeError("原生唤醒调用失败：" + errors[0])
        return n

    def refresh_mowers(self):
        """刷新小推车: 逐行检查, 该行已有小推车就不刷新, 只给缺的行走补。

        游戏的 mower_restore 是"按行无差别新建", 同一行会叠出第二辆推车,
        所以补完之后要把已有行里新冒出来的那些删掉, 保证一行只有一辆。
        """
        before = self.mower_seats()
        occupied = {row for row, _ in before}
        old_ptrs = {ptr for _, ptr in before}
        try:
            game = self.modern(remote=True)
            actions = game.actions
            actions.check("刷新小推车")
            conv = actions.conv
            frag = conv.mower_restore(actions.board(), asm=conv.asm_factory(), terminate=False)
            actions._run(frag, "刷新小推车")
            added = 0
            filled = set()
            for row, ptr in self.mower_seats():
                if ptr in old_ptrs:
                    continue  # 本来就有的, 不动
                if row in occupied or row in filled:
                    self._delete_mower(actions, ptr)  # 该行已有推车, 删掉新叠的
                else:
                    filled.add(row)
                    added += 1
        except Exception as exc:
            raise RuntimeError("刷新小推车失败: %s" % exc)
        return added, len(occupied)

    def mower_seats(self):
        """返回 [(行号, 推车对象地址)], 只含还活着的推车。"""
        st = self.state()
        board = st.get("board") if st else 0
        if not board:
            return []
        base = self.read_u32(board + OFF_MOWER_PTR)
        count = self.read_i32(board + OFF_MOWER_COUNT)
        if not base or count <= 0:
            return []
        out = []
        for i in range(min(count, MOWER_SLOT_MAX)):
            mp = base + i * MOWER_STRIDE
            if self.read_u8(mp + MOWER_DEAD):
                continue
            row = self.read_i32(mp + MOWER_ROW)
            if 0 <= row <= 5:
                out.append((row, mp))
        return out

    def _delete_mower(self, actions, mower):
        conv = actions.conv
        frag = conv.mower_delete(int(mower), asm=conv.asm_factory(), terminate=False)
        try:
            actions._run(frag, "移除叠出的小推车")
        except Exception:
            pass

    def vase_xray(self, enabled=True):
        st = self.state()
        board = st.get("board") if st else 0
        if not board:
            return 0
        n = self.read_i32(board + OFF_VASE_COUNT)
        if n <= 0 or n > 35:
            return 0
        base = self.read_u32(board + OFF_VASE_ARRAY)
        if not base:
            return 0
        cnt = 0
        for i in range(n):
            off = base + i * VASE_STRIDE + VASE_VISIBLE
            if self._write_i32(off, 100 if enabled else 0):
                cnt += 1
        return cnt

    def set_coins(self, value=999990):
        """设置金币(参数是游戏里显示的金币数, 内部换算成 ×10 的存档单位)。"""
        info = self.player_info()
        if not info:
            return None
        raw = max(0, min(COINS_RAW_MAX, int(value) // COINS_UNIT))
        if self._write_i32(info + COINS_OFF, raw):
            return self.read_i32(info + COINS_OFF) * COINS_UNIT
        return None

    def set_zombie_size(self, scale=1.0):
        zptr = (self.state() or {}).get("zombie_ptr") or 0
        if not zptr:
            return 0
        n = 0
        for z in self.zombies():
            off = zptr + z["index"] * ZOMBIE_STRIDE
            if self._write_f32(off + Z_SIZE, scale):
                n += 1
        return n

    def set_zombie_hp_max(self, value=270):
        zptr = (self.state() or {}).get("zombie_ptr") or 0
        if not zptr:
            return 0
        n = 0
        for z in self.zombies():
            off = zptr + z["index"] * ZOMBIE_STRIDE
            self._write_i32(off + Z_BODY_MAX, value)
            self._write_i32(off + Z_BODY_HP, value)
            n += 1
        return n

    def projectiles(self):
        st = self.state()
        if not st or not st.get("board"):
            return []
        board = st["board"]
        pptr = self.read_u32(board + OFF_PROJ_ARRAY)
        pmax = self.read_i32(board + OFF_PROJ_MAX)
        if not pptr or pmax <= 0 or pmax > 1000:
            return []
        data = self._read(pptr, pmax * PROJECTILE_STRIDE)
        if not data or len(data) < pmax * PROJECTILE_STRIDE:
            return []
        out = []
        for i in range(pmax):
            base = i * PROJECTILE_STRIDE
            if data[base + PJ_DEAD]:
                continue
            row = struct.unpack_from("<i", data, base + PJ_ROW)[0]
            mtype = struct.unpack_from("<i", data, base + PJ_MOTION)[0]
            ptype = struct.unpack_from("<i", data, base + PJ_TYPE)[0]
            if row < 0 or row > 5 or mtype < 0 or mtype > 20:
                continue
            if ptype not in TRACKABLE_PROJECTILE_TYPES:
                continue
            x, y, z = struct.unpack_from("<fff", data, base + PJ_X)
            if not (-500.0 < x < 1400.0) or not (-500.0 < y < 900.0):
                continue
            out.append({"index": i, "row": row, "type": ptype, "motion": mtype,
                        "x": x, "y": y, "z": z})
        return out

    def home_projectiles(self):
        """香蒲化: 把场上所有植物子弹改写成追踪弹。

        做法: 统一改成直行类运动(引擎每帧按 mVelX/mVelY 推进)，脚本周期性把
        速度方向改写为"指向最近僵尸命中盒中心"，并把子弹所在行同步到目标行，
        这样原本只在本行判定命中的子弹也能跨行命中。投掷类子弹额外压平高度，
        否则会因为 z 高度不在落地判定范围内而永远打不到僵尸。

        目标只挑"此刻真能被普通子弹命中"的僵尸(Zombie::CanBeHit, 0x5466CE):
        潜水僵尸沉在水下时(类型 11 且 +0x51 == 0)引擎判定打不到, 气球飘在空中 /
        矿工在地下时 +0xBE 非 0 也打不到。以前不看这些, 照样把子弹引过去, 全打在
        空气里, 还被"卡住清理"删掉 —— 表现就是"潜水僵尸浮头啃植物了却没有任何追踪
        效果"。现在这类僵尸一律不瞄, 它们一露头(标志翻转)立刻重新成为目标。
        每颗子弹锁定一个目标(不再每帧挑最近的乱横跳), 真打不动就把该僵尸拉黑换个
        目标继续追, 全场都打不动才让它消失。
        """
        st = self.state()
        board = st.get("board") if st else 0
        pptr = self.read_u32(board + OFF_PROJ_ARRAY) if board else 0
        if not pptr:
            return 0

        aims_all = []
        aims = []
        for z in self.zombies():
            if z["dead"] or z["hp"] <= 0:
                continue
            w, h = BOX_SIZE.get(z["type"], DEFAULT_BOX)
            aim = (z["row"], z["x"] + w * 0.5, z["y"] + h * 0.45, z["index"])
            aims_all.append(aim)
            # 只瞄"现在真能打中"的: 潜水僵尸沉在水里时(type 11 且 +0x51 == 0),
            # 引擎 Zombie::CanBeHit(0x5466CE) 直接判"打不到", 瞄它等于白送子弹;
            # 它一浮出水面啃植物(+0x51 非 0)立刻重新成为目标。
            if zombie_hittable(z):
                aims.append(aim)
        if not aims:
            aims = aims_all  # 全场都暂时打不到(比如都在水里), 只能照旧指过去
        aim_at = {a[3]: a for a in aims}

        now = time.time()
        track = self._pj_track
        seen = set()
        moved = 0
        for p in self.projectiles():
            idx = p["index"]
            seen.add(idx)
            px, py = p["x"], p["y"]
            base = pptr + idx * PROJECTILE_STRIDE
            rec = track.get(idx)
            if rec is None or now - rec["seen"] > 0.5:
                rec = {"min": None, "improved": now, "near": None,
                       "target": None, "black": set()}
            rec["seen"] = now
            track[idx] = rec
            if not aims:
                rec["target"] = None
                continue

            # 拉黑只对"现在打不到"的僵尸有效: 它一露头(进回 aim_at)就自动解禁。
            if rec["black"]:
                rec["black"] = {i for i in rec["black"] if i not in aim_at}
            # 锁定目标: 选定了就死追, 只有它没了/打不到才换。原来每帧挑"最近"
            # 会让子弹在几个僵尸之间来回横跳, 画锯齿而且更容易被判成卡住。
            ti = rec.get("target")
            if ti not in aim_at:
                ti = None
            if ti is None:
                pool = [a for a in aims if a[3] not in rec["black"]] or aims
                row, tx, ty, ti = min(
                    pool, key=lambda a: (a[1] - px) ** 2 + (a[2] - py) ** 2)
                rec["target"] = ti
                rec["min"] = None
                rec["improved"] = now
                rec["near"] = None
            else:
                row, tx, ty, _ = aim_at[ti]

            dx, dy = tx - px, ty - py
            dist = (dx * dx + dy * dy) ** 0.5
            if rec["min"] is None or dist < rec["min"] - 1.0:
                rec["min"] = dist
                rec["improved"] = now
            if dist <= HOMING_STUCK_RADIUS:
                if rec["near"] is None:
                    rec["near"] = now
            else:
                rec["near"] = None

            # 贴着目标磨蹭/长期没靠近 = 这个僵尸打不动(特殊状态)。先把它拉黑
            # 换下一个目标, 全场都拉黑了才让子弹消失 —— 不再无缘无故删子弹。
            if (rec["near"] is not None and now - rec["near"] > HOMING_STUCK_SECONDS) \
                    or now - rec["improved"] > HOMING_STALL_SECONDS:
                rec["black"].add(ti)
                rec["target"] = None
                rec["min"] = None
                rec["improved"] = now
                rec["near"] = None
                if not [a for a in aims if a[3] not in rec["black"]]:
                    self.write_u8(base + PJ_DEAD, 1)
                    track.pop(idx, None)
                continue
            if dist < 0.5:
                continue
            speed = min(HOMING_SPEED, dist)

            if p["motion"] != HOMING_TRACK_MOTION:
                self._write_i32(base + PJ_MOTION, HOMING_TRACK_MOTION)
            self._write_f32(base + PJ_VEL_X, dx / dist * speed)
            self._write_f32(base + PJ_VEL_Y, dy / dist * speed)
            self._write_f32(base + PJ_VEL_Z, 0.0)
            if p["type"] in LOB_PROJECTILE_TYPES:
                self._write_f32(base + PJ_Z, 0.0)
            if p["row"] != row:
                self._write_i32(base + PJ_ROW, int(row))
            moved += 1

        for idx in [i for i in track if i not in seen]:
            track.pop(idx, None)
        return moved

    def loot_on_field(self):
        st = self.state()
        board = st.get("board") if st else 0
        if not board:
            return []
        cptr = self.read_u32(board + OFF_COIN_ARRAY)
        cmax = self.read_i32(board + OFF_COIN_MAX)
        if not cptr or cmax <= 0 or cmax > 1000:
            return []
        data = self._read(cptr, cmax * COIN_STRIDE)
        if not data:
            return []
        addrs = []
        for i in range(cmax):
            base = i * COIN_STRIDE
            if len(data) < base + COIN_STRIDE:
                break
            if data[base + COIN_DEAD] or data[base + COIN_COLLECTING]:
                continue
            ctype = struct.unpack_from("<i", data, base + COIN_TYPE)[0]
            if ctype not in LOOT_TYPES:
                continue
            addrs.append(cptr + base)
        return addrs

    def collect_loot(self):
        addrs = self.loot_on_field()
        if not addrs:
            return 0
        game = self.modern(remote=True)
        actions = game.actions
        actions.check("自动收金币")
        n = 0
        for start in range(0, len(addrs), 20):
            chunk = addrs[start:start + 20]
            frag = actions.conv.coin_collect_many(chunk)
            actions._run(frag, "自动收金币")
            n += len(chunk)
        return n

    def unlock_all_modes(self, finished=1):
        info = self.player_info()
        if not info:
            return False
        return self._write_i32(info + ADVENTURE_FINISHED_OFF, int(finished))

    def _main_menu(self):
        game = self.modern(remote=True)
        from pvztools.control.menu import MainMenu
        return MainMenu(game.session, game.profile, game._executor, game._observer)

    def start_adventure(self):
        return self._main_menu().start_adventure(wait=12.0)

    def start_mode(self, mode):
        return self._main_menu().start_mode(int(mode), allow_other=True, wait=12.0)


def find_game_hwnd(pid):
    import win32process
    found = []

    def cb(hwnd, _):
        if win32gui.IsWindowVisible(hwnd) and win32gui.GetWindowText(hwnd):
            _, wpid = win32process.GetWindowThreadProcessId(hwnd)
            if wpid == pid:
                l, t, r, b = win32gui.GetClientRect(hwnd)
                found.append(((r - l) * (b - t), hwnd))
        return True

    win32gui.EnumWindows(cb, None)
    if not found:
        return None
    found.sort(reverse=True)
    return found[0][1]


def run_overlay(pvz):
    import tkinter as tk
    from tkinter import messagebox, simpledialog

    root = tk.Tk()
    root.overrideredirect(True)
    root.attributes("-topmost", True)
    transparent = "#010101"
    root.configure(bg=transparent)
    root.attributes("-transparentcolor", transparent)
    canvas = tk.Canvas(root, bg=transparent, highlightthickness=0, bd=0)
    canvas.pack(fill="both", expand=True)

    _set_noactivate(root)

    ui = {
        "zombie": True, "plant": False, "autosun": False, "panel": False,
        "wake": False, "vase": False, "big_zombie": False,
        "zhp_idx": 0,
        "msg": "", "msg_until": 0.0, "hits": [], "hwnd": None, "cursor": "",
        "garden": None, "garden_at": 0.0,
        "scroll": 0, "k": 1.0,
        "plant_anywhere": False, "free_planting": False, "no_cooldown": False,
        "shoot_fast": False, "butter": False, "wake_patch": False, "invincible": False,
        "unlimited_cards": False, "speed_value": 1.0,
        "homing": False, "loot_at": 0.0, "home_at": 0.0, "shoot_at": 0.0,
    }
    keys = {}
    user32 = ctypes.windll.user32
    last_attach = [0.0]

    def key_pressed(vk):
        down = bool(user32.GetAsyncKeyState(vk) & 0x8000)
        prev = keys.get(vk, False)
        keys[vk] = down
        return down and not prev

    def ctrl_down():
        return bool(user32.GetAsyncKeyState(VK_CONTROL) & 0x8000)

    def set_msg(text):
        ui["msg"] = text
        ui["msg_until"] = time.time() + 3.0

    def act_panel():
        ui["panel"] = not ui["panel"]

    def act_zombie():
        ui["zombie"] = not ui["zombie"]
        set_msg("僵尸透视: " + ("开" if ui["zombie"] else "关"))

    def act_plant():
        ui["plant"] = not ui["plant"]
        set_msg("植物透视: " + ("开" if ui["plant"] else "关"))

    def act_weak():
        if not pvz.pm:
            return
        n = pvz.weaken_zombies()
        set_msg("僵尸残血: %d 只" % n)

    def act_sun():
        if not pvz.pm:
            return
        v = pvz.set_sun(SUN_TARGET)
        set_msg(("阳光 -> %d" % v) if v is not None else "未进入关卡")

    def act_care():
        if not pvz.pm:
            return
        st = pvz.care_garden()
        if st is None:
            set_msg("照顾花园: 还没找到玩家存档")
            return
        if st["total"] == 0:
            set_msg("照顾花园: 存档里还没有盆栽")
            return
        if st["plants"] == 0:
            set_msg("照顾花园: %d 株植物现在都不需要照顾" % st["total"])
            return
        parts = []
        for key, label in (("water", "浇水"), ("fertilize", "施肥"),
                           ("bug", "除虫"), ("music", "音乐")):
            if st[key]:
                parts.append("%s×%d" % (label, st[key]))
        set_msg("照顾花园: %s (%d/%d 株)" % (" ".join(parts), st["plants"], st["total"]))

    def act_refill():
        if not pvz.pm:
            set_msg("补花园道具: 未附加进程")
            return
        stock = pvz.garden_stock()
        if stock is None:
            set_msg("补花园道具: 还没找到玩家存档")
            return
        labels = {k: l for k, _o, l, _p, _t in GARDEN_ITEMS}
        prices = {k: p for k, _o, _l, p, _t in GARDEN_ITEMS}
        plan = {}
        for key, _off, _label, _price, target in GARDEN_ITEMS:
            need = target - int(stock[key])
            if need > 0:
                plan[key] = need
        if not plan:
            set_msg("补花园道具: 库存都够了(金币 %d)" % stock["coins"])
            return
        lines = []
        cost = 0
        for key, need in plan.items():
            sub = need * prices[key]
            cost += sub
            lines.append("%s ×%d（现有 %d，单价 %d）= %d 金币" % (
                labels[key], need, stock[key], prices[key], sub))
        body = "按商店价补货：\n" + "\n".join(lines) + "\n\n合计 %d 金币，现有 %d 金币。" % (
            cost, stock["coins"])
        if stock["coins"] < cost:
            messagebox.showwarning(
                "金币不足", body + "\n\n金币不够，还差 %d，本次没有购买。" % (cost - stock["coins"]),
                parent=root)
            set_msg("补花园道具: 金币不足(需 %d，有 %d)，未购买" % (cost, stock["coins"]))
            return
        if not messagebox.askyesno("用金币补花园道具", body + "\n\n确认购买？", parent=root):
            set_msg("补花园道具: 已取消")
            return
        res = pvz.buy_garden_items(plan)
        if not res or not res.get("ok"):
            reason = (res or {}).get("reason")
            set_msg("补花园道具失败: " + {
                "nostock": "找不到存档", "poor": "金币不足",
                "write": "写内存失败", "nothing": "无需购买",
            }.get(reason, str(reason)))
            return
        set_msg("补花园道具: 花 %d 金币买好，余 %d 金币" % (res["cost"], res["coins"]))

    def act_invincible():
        want = not ui["invincible"]
        if not pvz.pm:
            ui["invincible"] = want
            set_msg("植物无敌: " + ("开" if want else "关"))
            return
        try:
            pvz.set_plant_invincible(want)
        except Exception as exc:
            set_msg("植物无敌失败: %s" % exc)
            return
        ui["invincible"] = want
        if want:
            n = pvz.heal_plants(True)
            set_msg("植物无敌: 开（被啃/爆炸/压扁等伤害已拦截, %d 株满血）" % n)
        else:
            set_msg("植物无敌: 关（补丁已还原）")

    def act_autosun():
        if not ui["autosun"]:
            ok = pvz.set_auto_collect(True)
            if ok is not True:
                set_msg("自动收阳光: 补丁写入失败" if ok is False
                        else "自动收阳光: 未找到游戏进程")
                return
            ui["autosun"] = True
            ui["loot_at"] = 0.0
            set_msg("自动收阳光+金币: 开（阳光走补丁，金币调原生 Coin::Collect 收）")
        else:
            pvz.set_auto_collect(False)
            ui["autosun"] = False
            set_msg("自动收阳光+金币: 关")

    def act_wake():
        if not pvz.pm:
            set_msg("蘑菇清醒: 未附加进程")
            return
        want = not ui["wake"]
        if not want:
            if ui.get("wake_patch", False):
                try:
                    pvz.set_verified_patch("mushrooms_awake", False)
                except Exception as exc:
                    set_msg("关闭蘑菇清醒补丁失败: %s" % exc)
                    return
            ui["wake_patch"] = False
            ui["wake"] = False
            set_msg("蘑菇清醒: 关")
            return

        try:
            pvz.set_verified_patch("mushrooms_awake", True)
            ui["wake_patch"] = True
        except Exception as exc:
            ui["wake_patch"] = False
            print("[蘑菇清醒] 预防新睡眠补丁不可用，将持续调用原生唤醒函数：", exc)

        ui["wake"] = True
        try:
            n = pvz.wake_mushrooms()
            set_msg("蘑菇清醒: 已唤醒 %d 株并移除睡眠动画" % n)
        except Exception as exc:
            set_msg("蘑菇清醒补丁已%s，但清除现有 Zzzzz 动画失败: %s" %
                    ("开启" if ui["wake_patch"] else "不可用", exc))

    def act_freeze():
        if not pvz.pm:
            return
        n = pvz.freeze_zombies()
        set_msg("僵尸冻结: %d 只" % n)

    def act_slow():
        if not pvz.pm:
            return
        n = pvz.slow_zombies()
        set_msg("僵尸减速: %d 只" % n)

    def act_hypno():
        if not pvz.pm:
            return
        n = pvz.hypnotize_all_zombies()
        set_msg("魅惑全部僵尸: %d 只" % n)

    def act_onehit():
        if not pvz.pm:
            return
        n = pvz.one_hit_kill_all()
        set_msg("一键秒杀(状态=3): %d 只" % n)

    def act_mower_refresh():
        if not pvz.pm:
            set_msg("刷新小推车: 未附加进程")
            return
        try:
            added, skipped = pvz.refresh_mowers()
            if not added and not skipped:
                set_msg("刷新小推车: 各线都已有小推车, 未刷新")
            else:
                set_msg("刷新小推车: 补 %d 线, 跳过 %d 线(已有)" % (added, skipped))
        except Exception as exc:
            set_msg("刷新小推车失败: %s" % exc)

    def act_vase():
        if not pvz.pm:
            return
        want = not ui["vase"]
        n = pvz.vase_xray(want)
        ui["vase"] = want
        set_msg("花瓶透视: " + ("开" if want else "关") + " (%d 个)" % n)

    def act_coins():
        if not pvz.pm:
            return
        v = pvz.set_coins(999990)
        set_msg("金币 -> %s" % (v if v is not None else "读不到存档"))

    def act_zsize():
        if not pvz.pm:
            return
        ui["big_zombie"] = not ui["big_zombie"]
        scale = 1.0 if ui["big_zombie"] else 0.5
        n = pvz.set_zombie_size(scale)
        set_msg("僵尸大小 -> %.1f (%d 只)" % (scale, n))

    def act_zhp():
        if not pvz.pm:
            return
        ui["zhp_idx"] = (ui["zhp_idx"] + 1) % len(ZHP_CYCLE)
        val = ZHP_CYCLE[ui["zhp_idx"]]
        n = pvz.set_zombie_hp_max(val)
        set_msg("僵尸血量 -> %d (%d 只)" % (val, n))

    def act_skip_level():
        if not pvz.pm:
            set_msg("跳关: 未附加进程")
            return
        cur = pvz.get_adventure_level()
        if cur is None:
            set_msg("跳关: 读不到玩家存档")
            return
        level = simpledialog.askinteger(
            "冒险跳关",
            "当前关卡: %d\n输入目标关卡 (1~50)\n1-1=1, 1-10=10, 2-1=11, ..., 5-10=50" % cur,
            minvalue=1, maxvalue=50, parent=root
        )
        if level is None:
            return
        ok = pvz.set_adventure_level(level)
        if not ok:
            set_msg("跳关写入失败")
            return
        now = pvz.get_adventure_level()
        note = "跳关 -> 关卡 %d (当前读回 %s)" % (level, now)
        try:
            cur_ui = int((pvz.state() or {}).get("game_ui") or 0)
        except Exception:
            cur_ui = -1
        if cur_ui == 1:
            try:
                pvz.start_adventure()
                note += "，已直接进入"
            except Exception as exc:
                note += "，自动进入失败(%s)，请手动点冒险模式" % exc
        else:
            note += "；请退回主菜单后再点一次此按钮(或回主菜单重新进冒险)"
        set_msg(note)

    def act_plant_anywhere():
        want = not ui["plant_anywhere"]
        try:
            pvz.set_verified_patch("place_anywhere", want)
            kelp_ok = pvz.set_tangle_kelp_fix(want)
            ui["plant_anywhere"] = want
            if want:
                set_msg("任意地形种植: 开（点卡片后可种水里/屋顶/墓碑/已有植物上）"
                        + ("" if kelp_ok else " (缠绕水草补丁未通过字节校验)"))
            else:
                set_msg("任意地形种植: 关")
        except Exception as exc:
            set_msg("当前 GOTY 地址表未提供/未通过校验此补丁: %s" % exc)

    def act_unlimited_cards():
        want = not ui["unlimited_cards"]
        try:
            ok = pvz.set_unlimited_cards(want)
        except Exception as exc:
            set_msg("卡牌无限制失败: %s" % exc)
            return
        if not ok:
            set_msg("卡牌无限制: 原始字节不匹配，未写入")
            return
        ui["unlimited_cards"] = want
        set_msg("卡牌无限制(紫卡不用底座, 地形仍按规则): " + ("开" if want else "关"))

    def act_free_planting():
        want = not ui["free_planting"]
        if not pvz.pm:
            set_msg("免阳光种植: " + ("开" if want else "关"))
            return
        try:
            n = pvz.set_free_planting(want)
        except Exception as exc:
            set_msg("免阳光种植失败: %s" % exc)
            return
        ui["free_planting"] = want
        if want:
            set_msg("免阳光种植: 开（%d 种植物的价格已清零, 冷却/紫卡前置不受影响）" % n)
        else:
            set_msg("免阳光种植: 关（价格已恢复）")

    def act_no_cooldown():
        ui["no_cooldown"] = not ui["no_cooldown"]
        if ui["no_cooldown"]:
            try:
                n = pvz.set_no_cooldown()
                set_msg("无冷却刷新已开启（%d 个卡槽）" % n)
            except Exception as exc:
                ui["no_cooldown"] = False
                set_msg(str(exc))
        else:
            set_msg("无冷却刷新: 关")

    def act_shoot_interval():
        want = not ui["shoot_fast"]
        ui["shoot_fast"] = want
        if not pvz.pm:
            set_msg("缩短发射间隔: " + ("开" if want else "关"))
            return
        try:
            if want:
                n = pvz.reduce_shoot_interval()
                ui["shoot_at"] = time.time()
                set_msg("缩短发射间隔 ≈1/3 间隔 (%d 株射手/投手)" % n)
            else:
                pvz.restore_shoot_interval()
                set_msg("缩短发射间隔: 关（已恢复原间隔）")
        except Exception as exc:
            ui["shoot_fast"] = False
            set_msg("缩短发射间隔失败: %s" % exc)

    def act_butter():
        want = not ui["butter"]
        last = None
        for name in ("always_butter", "lock_butter", "kernel_pult_butter"):
            try:
                pvz.set_verified_patch(name, want)
                ui["butter"] = want
                set_msg("玉米投手永久黄油: " + ("开" if want else "关"))
                return
            except Exception as exc:
                last = exc
        set_msg("当前 GOTY 地址表未提供/未通过校验永久黄油补丁: %s" % last)

    def act_speed():
        try:
            val = simpledialog.askfloat(
                "游戏速度", "输入倍数（0.05 ~ 10.0，1.0 为正常速度）：",
                initialvalue=float(ui.get("speed_value", 1.0)),
                minvalue=0.05, maxvalue=10.0, parent=root)
        except Exception as exc:
            set_msg("设置速度失败: %s" % exc)
            return
        if val is None:
            return
        ui["speed_value"] = float(val)
        try:
            actual = pvz.set_game_speed(ui["speed_value"])
            set_msg("游戏速度: %.2fx" % actual)
        except Exception as exc:
            set_msg(str(exc))

    def act_spawn_zombie():
        ztype = simpledialog.askstring(
            "自由召唤僵尸", "僵尸名称或编号（例如：普通僵尸、普僵、路障、红眼巨人、0）",
            initialvalue="普通僵尸", parent=root)
        if ztype is None or not ztype.strip():
            return
        row = simpledialog.askinteger("自由召唤僵尸", "行数（1-6）", minvalue=1, maxvalue=6, parent=root)
        if row is None:
            return
        col = simpledialog.askinteger("自由召唤僵尸", "列数（1-9）", minvalue=1, maxvalue=9, parent=root)
        if col is None:
            return
        try:
            pvz.summon_zombie(ztype, row, col)
            set_msg("已请求召唤僵尸 %s，位置 R%d C%d" % (ztype, row, col))
        except Exception as exc:
            set_msg(str(exc))

    def act_plant_at():
        plant_type = simpledialog.askinteger("按格坐标种植", "植物编号 0-47（0=豌豆射手）", minvalue=0, maxvalue=47, parent=root)
        if plant_type is None:
            return
        row = simpledialog.askinteger("按格坐标种植", "行数（1-6）", minvalue=1, maxvalue=6, parent=root)
        if row is None:
            return
        col = simpledialog.askinteger("按格坐标种植", "列数（1-9）", minvalue=1, maxvalue=9, parent=root)
        if col is None:
            return
        try:
            idx = pvz.plant_at(plant_type, row, col)
            set_msg("种植完成，植物对象 #%s" % idx)
        except Exception as exc:
            set_msg(str(exc))

    def act_move_plant():
        old_row = simpledialog.askinteger("移动已种植物", "原位置行数（1-6）", minvalue=1, maxvalue=6, parent=root)
        if old_row is None:
            return
        old_col = simpledialog.askinteger("移动已种植物", "原位置列数（1-9）", minvalue=1, maxvalue=9, parent=root)
        if old_col is None:
            return
        new_row = simpledialog.askinteger("移动已种植物", "目标位置行数（1-6）", minvalue=1, maxvalue=6, parent=root)
        if new_row is None:
            return
        new_col = simpledialog.askinteger("移动已种植物", "目标位置列数（1-9）", minvalue=1, maxvalue=9, parent=root)
        if new_col is None:
            return
        try:
            pvz.move_plant(old_row, old_col, new_row, new_col)
            set_msg("移动完成（重新种植；血量/状态/充能不会保留）")
        except Exception as exc:
            set_msg(str(exc))

    def act_homing():
        want = not ui["homing"]
        ui["homing"] = want
        if not want:
            try:
                pvz.restore_plant_rows()
            except Exception:
                pass
            set_msg("子弹追踪(香蒲式): 关")
            return
        if not pvz.pm:
            set_msg("子弹追踪(香蒲式): 开")
            return
        try:
            pvz.auto_fire_shooters()
            n = pvz.home_projectiles()
        except Exception as exc:
            ui["homing"] = False
            set_msg("子弹追踪开启失败: %s" % exc)
            return
        set_msg("子弹追踪(香蒲式): 开 (当前引导 %d 发)" % n)

    def act_unlock_modes():
        if not pvz.pm:
            set_msg("解锁全部模式: 未附加进程")
            return
        ok = pvz.unlock_all_modes(1)
        if not ok:
            set_msg("解锁全部模式: 写不到玩家存档")
            return
        extra = ""
        try:
            pvz.set_verified_patch("show_limbo_page", True)
            extra = " + 隐藏关卡页"
        except Exception:
            pass
        set_msg("已解锁全部隐藏模式(小游戏/解谜/生存)%s；退回主菜单即可看到" % extra)

    def act_enter_mode():
        if not pvz.pm:
            set_msg("进入模式: 未附加进程")
            return
        mode = simpledialog.askinteger(
            "直接进入模式（需在主菜单）",
            "输入模式编号：\n"
            "11-15  生存无尽 (11白天/12黑夜/13泳池/14浓雾/15屋顶)\n"
            "16-49  迷你游戏 (16豌豆大战僵尸 / 17坚果保龄球 / 35最终BOSS…)\n"
            "51-60  花瓶终结者 (60=无尽)\n"
            "61-70  我是僵尸 (70=无尽)",
            minvalue=1, maxvalue=70, parent=root)
        if mode is None:
            return
        try:
            new_ui = pvz.start_mode(mode)
            set_msg("已进入模式 %d (game_ui=%s)" % (mode, new_ui))
        except Exception as exc:
            set_msg(str(exc))

    def focus_game():
        h = ui.get("hwnd")
        if h:
            try:
                if user32.GetForegroundWindow() != h:
                    win32gui.SetForegroundWindow(h)
            except Exception:
                pass

    def on_click(ev):
        for x0, y0, x1, y1, fn in reversed(ui["hits"]):
            if x0 <= ev.x <= x1 and y0 <= ev.y <= y1:
                try:
                    fn()
                except Exception as exc:
                    set_msg("操作失败: %s" % exc)
                focus_game()
                return

    def on_move(ev):
        over = any(x0 <= ev.x <= x1 and y0 <= ev.y <= y1 for x0, y0, x1, y1, _ in ui["hits"])
        want = "hand2" if over else ""
        if want != ui["cursor"]:
            ui["cursor"] = want
            try:
                canvas.configure(cursor=want)
            except Exception:
                pass

    def on_wheel(ev):
        if not ui["panel"]:
            return
        k = ui.get("k", 1.0)
        step = int(round(30 * k))
        ui["scroll"] -= int(ev.delta / 120) * step
        if ui["scroll"] < 0:
            ui["scroll"] = 0

    canvas.bind("<Button-1>", on_click)
    canvas.bind("<Motion>", on_move)
    canvas.bind_all("<MouseWheel>", on_wheel)

    def draw_outlined_text(x, y, text, fill, font, anchor="sw"):
        for dx, dy in ((-1, 0), (1, 0), (0, -1), (0, 1)):
            canvas.create_text(x + dx, y + dy, text=text, anchor=anchor,
                               fill=TEXT_OUTLINE, font=font)
        canvas.create_text(x, y, text=text, anchor=anchor, fill=fill, font=font)

    print("透视浮窗已启动: 请保持游戏窗口可见 (F12 结束)")

    def tick():
        try:
            hwnd = find_game_hwnd(pvz.pid) if pvz.pm else None
            if not hwnd:
                root.withdraw()
                now = time.time()
                if now - last_attach[0] > 2.0:
                    last_attach[0] = now
                    pvz.attach()
                root.after(300, tick)
                return
            ui["hwnd"] = hwnd
            l, t = win32gui.ClientToScreen(hwnd, (0, 0))
            _, _, cw, ch = win32gui.GetClientRect(hwnd)
            if cw <= 0 or ch <= 0:
                root.withdraw()
                root.after(300, tick)
                return
            # 浮窗比游戏客户区更宽: 左侧多出 dx 放控制面板, 右侧多出 dx2 放信息栏,
            # 两者都在游戏窗口外面。屏幕空间不够时对应的一侧退回窗口内显示。
            sx, sy = cw / float(CLIENT_W), ch / float(CLIENT_H)
            k = max(0.8, min(sx, sy))
            ui["k"] = k
            want_dx = int(round(272 * k))
            dx = want_dx if l >= want_dx else 0
            sw = root.winfo_screenwidth()
            want_dx2 = max(int(round(150 * k)), int(ui.get("right_w") or 0))
            dx2 = want_dx2 if sw - (l - dx) - cw >= want_dx2 else 0
            root.geometry("%dx%d+%d+%d" % (cw + dx + dx2, ch, l - dx, t))
            root.deiconify()
            canvas.delete("all")
            ui["hits"] = []
            font_sz = max(9, int(round(9 * k)))
            font_cfg = ("Microsoft YaHei", font_sz, "bold")
            font_hud = ("Microsoft YaHei", max(9, int(round(10 * k))), "bold")
            font_btn = ("Microsoft YaHei", max(9, int(round(10 * k))), "bold")

            st = pvz.state() or {}
            board_ok = bool(st.get("board"))
            sun = st.get("sun", 0) if board_ok else 0
            zs = pvz.zombies() if board_ok else []
            ps = pvz.plants() if board_ok else []

            if time.time() - ui["garden_at"] > 0.4:
                ui["garden_at"] = time.time()
                try:
                    ui["garden"] = pvz.garden_summary() if pvz.pm else None
                except Exception:
                    ui["garden"] = None
            summ = ui["garden"]

            if ctrl_down():
                if key_pressed(VK_F1): act_hypno()
                if key_pressed(VK_F2): act_onehit()
                if key_pressed(VK_F3): act_mower_refresh()
                if key_pressed(VK_F4): act_vase()
                if key_pressed(VK_F5): act_coins()
                if key_pressed(VK_F6): act_slow()
                if key_pressed(VK_F7): act_zsize()
                if key_pressed(VK_F8): act_no_cooldown()
                if key_pressed(VK_F9): act_zhp()
                if key_pressed(VK_F10): act_speed()
                if key_pressed(VK_F11): act_wake()
                if key_pressed(VK_F12): act_skip_level()
            else:
                if key_pressed(VK_F1): act_zombie()
                if key_pressed(VK_F2): act_plant()
                if key_pressed(VK_F3): act_weak()
                if key_pressed(VK_F4): act_sun()
                if key_pressed(VK_F5): act_care()
                if key_pressed(VK_F6): act_invincible()
                if key_pressed(VK_F7): act_autosun()
                if key_pressed(VK_F8): act_panel()
                if key_pressed(VK_F9): act_refill()
                if key_pressed(VK_F11): act_freeze()
                if key_pressed(VK_F12):
                    pvz.restore_auto_collect()
                    root.destroy()
                    return

            if ui["autosun"] and pvz.pm:
                if pvz.read_u8(pvz.game_addr(AUTO_COLLECT_ADDR)) == AUTO_COLLECT_OFF:
                    pvz.set_auto_collect(True)

            if ui["autosun"] and pvz.pm and board_ok:
                if time.time() - ui.get("loot_at", 0.0) >= 0.3:
                    try:
                        pvz.collect_loot()
                    except Exception:
                        pass
                    ui["loot_at"] = time.time()

            if ui["homing"] and pvz.pm and board_ok:
                if time.time() - ui.get("home_at", 0.0) >= 0.03:
                    try:
                        pvz.auto_fire_shooters()
                        pvz.home_projectiles()
                    except Exception:
                        pass
                    ui["home_at"] = time.time()

            if ui["shoot_fast"] and pvz.pm and board_ok and ps:
                if time.time() - ui.get("shoot_at", 0.0) >= 0.5:
                    try:
                        pvz.reduce_shoot_interval()
                    except Exception as exc:
                        ui["shoot_fast"] = False
                        set_msg("缩短发射间隔已停止: %s" % exc)
                    ui["shoot_at"] = time.time()

            if ui["invincible"] and pvz.pm and board_ok and ps:
                if time.time() - ui.get("inv_at", 0.0) >= 0.5:
                    try:
                        pvz.heal_plants(True)
                    except Exception:
                        pass
                    ui["inv_at"] = time.time()

            if ui["no_cooldown"] and pvz.pm:
                if time.time() - ui.get("cooldown_at", 0) >= 0.35:
                    try:
                        pvz.set_no_cooldown()
                    except Exception as exc:
                        ui["no_cooldown"] = False
                        set_msg("无冷却刷新停止: %s" % exc)
                    ui["cooldown_at"] = time.time()

            if ui["wake"] and pvz.pm and board_ok and ps:
                if time.time() - ui.get("wake_at", 0.0) >= 0.5:
                    try:
                        pvz.wake_mushrooms()
                    except Exception as exc:
                        set_msg("蘑菇持續喚醒失敗: %s" % exc)
                    ui["wake_at"] = time.time()

            # ---- 植物透视 ----
            if board_ok and ui["plant"]:
                for p in ps:
                    px, py = int(p["x"] * sx), int(p["y"] * sy)
                    x0, y0 = px - int(8 * sx), py - int(22 * sy)
                    x1, y1 = px + int(72 * sx), py + int(78 * sy)
                    hurt = p["hp"] < p["max_hp"]
                    color = COLOR_PLANT_HURT if hurt else COLOR_PLANT
                    canvas.create_rectangle(x0, y0, x1, y1, outline=color, width=1)
                    label = "%s %d/%d" % (p["name"], p["hp"], p["max_hp"])
                    draw_outlined_text(x0, max(0, y0 - 1), label, color, font_cfg, anchor="sw")
                    ratio = max(0.0, min(1.0, p["hp"] / float(p["max_hp"])))
                    by0, by1 = y1 + 1, y1 + max(4, int(4 * sy))
                    canvas.create_rectangle(x0, by0, x1, by1, outline=color)
                    if ratio > 0:
                        canvas.create_rectangle(x0, by0, x0 + int((x1 - x0) * ratio), by1,
                                                fill=color, outline="")

            # ---- 僵尸透视 ----
            if board_ok and ui["zombie"]:
                for z in zs:
                    w, h = BOX_SIZE.get(z["type"], DEFAULT_BOX)
                    x, y = z["x"] + BOX_OFFSET_X, z["y"]
                    armor = z["helm"] + z["shield"]
                    label = "%s R%d HP:%d/%d" % (z["name"], z["row"] + 1, z["hp"], z["hp_max"])
                    if armor > 0:
                        label += "+%d" % armor
                    if z["type"] in THREAT_TYPES:
                        color = COLOR_SPECIAL
                    elif armor > 0:
                        color = COLOR_ARMOR
                    else:
                        color = COLOR_NORMAL
                    if x > CLIENT_W:
                        ay = int(min(max(y, 20), CLIENT_H - 20) * sy)
                        ax = cw - 8
                        canvas.create_polygon(
                            ax, ay,
                            ax - int(14 * sx), ay - int(10 * sy),
                            ax - int(14 * sx), ay + int(10 * sy),
                            fill=color, outline="#ffffff",
                        )
                        draw_outlined_text(
                            ax - int(20 * sx), ay,
                            "%s R%d 距%.0f" % (z["name"], z["row"] + 1, x - CLIENT_W),
                            color, font_cfg, anchor="e",
                        )
                    else:
                        x0, y0 = int(x * sx), int(y * sy)
                        x1, y1 = int((x + w) * sx), int((y + h) * sy)
                        canvas.create_rectangle(x0, y0, x1, y1, outline=color, width=2)
                        draw_outlined_text(x0, max(0, y0 - 2), label, color, font_cfg, anchor="sw")
                        ratio = max(0.0, min(1.0, z["hp"] / float(z["hp_max"] or 270)))
                        by0, by1 = y1 + 1, y1 + max(4, int(4 * sy))
                        canvas.create_rectangle(x0, by0, x1, by1, outline=color)
                        if ratio > 0:
                            canvas.create_rectangle(x0, by0, x0 + int((x1 - x0) * ratio), by1,
                                                    fill=color, outline="")

            # ---- 信息栏数据 ----
            pad = max(4, int(round(6 * k)))
            if board_ok:
                hurt_n = sum(1 for p in ps if p["hp"] < p["max_hp"])
                hud_items = [
                    ("阳光 %d" % sun, "#ffd83d"),
                    ("僵尸 %d" % len(zs), "#ff8a65"),
                    ("植物 %d" % len(ps), "#7ee787"),
                ]
                if hurt_n:
                    hud_items.append(("被啃 %d" % hurt_n, "#ffd60a"))
            else:
                hud_items = [("等待进入关卡…", "#9be7ff")]
            if summ and summ["total"] and (summ["water"] or summ["fertilizer"] or summ["bug"] or summ["music"]):
                gp = []
                for key, label in (("water", "水"), ("fertilizer", "肥"),
                                   ("bug", "虫"), ("music", "乐")):
                    if summ[key]:
                        gp.append("%s%d" % (label, summ[key]))
                hud_items.append(("花园 " + " ".join(gp), COLOR_GARDEN))

            # ---- 信息栏: 竖排, 贴在游戏窗口右侧外面、垂直居中, 背景透明 ----
            line_h = int(round(17 * k))
            inner = int(round(8 * k))
            text_w = 0
            tmp = []
            for text, col in hud_items:
                it = canvas.create_text(0, 0, text=text, anchor="w", fill=col, font=font_hud)
                tmp.append(it)
                b = canvas.bbox(it)
                if b:
                    text_w = max(text_w, b[2] - b[0])
            for it in tmp:
                canvas.delete(it)
            col_w = text_w + inner * 2
            ui["right_w"] = col_w
            if dx2:
                col_x = cw + inner
            else:
                col_x = cw - col_w + inner  # 右边没空间就贴游戏区右边缘
            total_h = len(hud_items) * line_h
            col_y = max(pad, (ch - total_h) // 2) + line_h // 2
            for i, (text, col) in enumerate(hud_items):
                draw_outlined_text(col_x, col_y + i * line_h, text, col, font_hud, anchor="w")

            # ---- 面板开关按钮(游戏窗口左上角) ----
            btn_y0 = pad
            btn_h = int(round(22 * k))
            active_n = (int(ui["zombie"]) + int(ui["plant"]) + int(ui["autosun"])
                        + int(ui["wake"]))
            btn_label = ("▼ 控制面板" if ui["panel"] else "▶ 控制面板")
            if active_n:
                btn_label += "  ●%d" % active_n
            bt = canvas.create_text(pad + int(round(9 * k)), btn_y0 + btn_h // 2, text=btn_label,
                                    anchor="w", fill=PANEL_TEXT, font=font_btn)
            tb = canvas.bbox(bt)
            btn_x1 = (tb[2] if tb else 120) + int(round(9 * k))
            btn_bg = canvas.create_rectangle(pad, btn_y0, btn_x1, btn_y0 + btn_h,
                                             fill=PANEL_BG, outline=PANEL_LINE)
            canvas.tag_lower(btn_bg, bt)
            ui["hits"].append((pad, btn_y0, btn_x1, btn_y0 + btn_h, act_panel))

            # ---- 展开面板: 默认画在游戏窗口左侧外面(负坐标, 最后整体右移 dx) ----
            if ui["panel"]:
                if dx:
                    pw = dx - 2 * pad
                    px0 = -dx + pad
                    panel_top = pad
                else:
                    pw = int(round(250 * k))
                    px0 = pad
                    panel_top = btn_y0 + btn_h + int(round(4 * k))
                panel_bottom = ch - pad
                footer_h = int(round(14 * k))
                content_top = panel_top + int(round(4 * k))
                content_bottom = panel_bottom - footer_h

                hdr_h = int(round(12 * k))
                row_h = int(round(18 * k))
                gap = max(1, int(round(1 * k)))

                rows = [
                    ("hdr", "① 视图透视"),
                    ("tog", "僵尸透视", ui["zombie"], "F1", act_zombie),
                    ("tog", "植物透视", ui["plant"], "F2", act_plant),
                    ("tog", "花瓶透视", ui["vase"], "Ctrl+F4", act_vase),

                    ("hdr", "② 阳光 / 经济"),
                    ("act", "阳光 9999", None, "F4", act_sun),
                    ("tog", "免阳光种植", ui["free_planting"], "开关", act_free_planting),
                    ("act", "无限金币", None, "Ctrl+F5", act_coins),
                    ("tog", "自动收阳光+金币", ui["autosun"], "F7", act_autosun),
                    ("act", "照顾花园", None, "F5", act_care),
                    ("act", "补满花园道具(金币)", None, "F9", act_refill),

                    ("hdr", "③ 种植 / 卡牌"),
                    ("tog", "任意地形种植", ui["plant_anywhere"], "开关", act_plant_anywhere),
                    ("tog", "卡牌无限制", ui["unlimited_cards"], "开关", act_unlimited_cards),
                    ("tog", "卡片无冷却", ui["no_cooldown"], "Ctrl+F8", act_no_cooldown),
                    ("act", "按格坐标种植物", None, "设置", act_plant_at),
                    ("act", "移动已种植物", None, "设置", act_move_plant),
                    ("tog", "蘑菇清醒", ui["wake"], "Ctrl+F11", act_wake),

                    ("hdr", "④ 植物强化"),
                    ("tog", "植物无敌", ui["invincible"], "F6", act_invincible),
                    ("tog", "缩短发射间隔", ui["shoot_fast"], "开关", act_shoot_interval),
                    ("tog", "子弹追踪", ui["homing"], "开关", act_homing),
                    ("act", "玉米永久黄油", None, "开关", act_butter),
                    ("act", "刷新小推车", None, "Ctrl+F3", act_mower_refresh),

                    ("hdr", "⑤ 僵尸控制"),
                    ("act", "僵尸残血", None, "F3", act_weak),
                    ("act", "僵尸冻结", None, "F11", act_freeze),
                    ("act", "僵尸减速", None, "Ctrl+F6", act_slow),
                    ("act", "魅惑全部", None, "Ctrl+F1", act_hypno),
                    ("act", "一键秒杀", None, "Ctrl+F2", act_onehit),
                    ("act", "大小切换", None, "Ctrl+F7", act_zsize),
                    ("act", "血量切换", None, "Ctrl+F9", act_zhp),
                    ("act", "自由召唤僵尸", None, "设置", act_spawn_zombie),

                    ("hdr", "⑥ 战局 / 关卡"),
                    ("act", "游戏速度倍数", None, "F10", act_speed),
                    ("act", "跳关", None, "Ctrl+F12", act_skip_level),
                    ("act", "解锁小游戏/解谜/生存", None, "设置", act_unlock_modes),
                    ("act", "直接进入模式(主菜单)", None, "设置", act_enter_mode),
                ]

                content_h = 0
                for r in rows:
                    content_h += (hdr_h if r[0] == "hdr" else row_h) + gap
                avail_h = max(0, content_bottom - content_top)
                max_scroll = max(0, content_h - avail_h)

                if ui["scroll"] > max_scroll:
                    ui["scroll"] = max_scroll
                if ui["scroll"] < 0:
                    ui["scroll"] = 0

                canvas.create_rectangle(px0, panel_top, px0 + pw, panel_bottom,
                                        fill=PANEL_BG, outline=PANEL_LINE)

                cy = content_top - ui["scroll"]
                for r in rows:
                    kind = r[0]
                    if kind == "hdr":
                        ry0, ry1 = cy, cy + hdr_h
                        if ry0 >= content_top and ry1 <= content_bottom:
                            canvas.create_text(px0 + int(round(8 * k)),
                                               ry0 + hdr_h // 2,
                                               text=r[1], anchor="w",
                                               fill=PANEL_DIM, font=font_btn)
                        cy += hdr_h + gap
                        continue
                    label, state, key, fn = r[1], r[2], r[3], r[4]
                    ry0, ry1 = cy, cy + row_h
                    if ry0 >= content_top and ry1 <= content_bottom:
                        canvas.create_rectangle(px0 + int(round(4 * k)), ry0,
                                                px0 + pw - int(round(4 * k)), ry1,
                                                fill=PANEL_ROW, outline="")
                        canvas.create_text(px0 + int(round(10 * k)), (ry0 + ry1) // 2,
                                           text=label, anchor="w",
                                           fill=PANEL_TEXT, font=font_btn)
                        if kind == "tog":
                            canvas.create_text(px0 + int(round(135 * k)), (ry0 + ry1) // 2,
                                               text=("开" if state else "关"), anchor="w",
                                               fill=(PANEL_ON if state else PANEL_OFF),
                                               font=font_btn)
                        canvas.create_text(px0 + pw - int(round(10 * k)), (ry0 + ry1) // 2,
                                           text=key, anchor="e",
                                           fill=PANEL_DIM, font=font_btn)
                        ui["hits"].append((px0, ry0, px0 + pw, ry1, fn))
                    cy += row_h + gap

                if max_scroll > 0:
                    bar_w = max(3, int(round(5 * k)))
                    bar_x = px0 + pw - bar_w - int(round(2 * k))
                    track_y0 = content_top
                    track_y1 = content_bottom
                    track_h = track_y1 - track_y0
                    if track_h > 0:
                        thumb_h = max(int(round(20 * k)),
                                      int(track_h * avail_h / max(1, content_h)))
                        thumb_y0 = track_y0 + int((track_h - thumb_h) *
                                                  (ui["scroll"] / max_scroll))
                        canvas.create_rectangle(bar_x, track_y0,
                                                bar_x + bar_w, track_y1,
                                                fill=PANEL_LINE, outline="")
                        canvas.create_rectangle(bar_x, thumb_y0,
                                                bar_x + bar_w, thumb_y0 + thumb_h,
                                                fill=PANEL_ON, outline="")
                    if ui["scroll"] > 0:
                        canvas.create_text(px0 + pw // 2, panel_top + int(round(8 * k)),
                                           text="▲ 滚轮向上", anchor="n",
                                           fill=PANEL_ON, font=font_btn)
                    if ui["scroll"] < max_scroll:
                        canvas.create_text(px0 + pw // 2, panel_bottom - int(round(10 * k)),
                                           text="▼ 滚轮向下", anchor="s",
                                           fill=PANEL_ON, font=font_btn)

                footer_text = ("F12 关闭 · 滚轮查看更多" if max_scroll > 0
                               else "F12 关闭 · 按钮/快捷键均可")
                canvas.create_text(px0 + int(round(8 * k)),
                                   panel_bottom - int(round(2 * k)),
                                   text=footer_text, anchor="sw",
                                   fill=PANEL_DIM, font=font_btn)

            if ui["msg"] and time.time() < ui["msg_until"]:
                draw_outlined_text(pad, ch - pad, ui["msg"], "#ffe066", font_hud, anchor="sw")

            # 整体右移 dx: 游戏内容对齐到游戏窗口, 面板留在窗口左侧外面
            if dx:
                canvas.move("all", dx, 0)
                ui["hits"] = [(hx0 + dx, hy0, hx1 + dx, hy1, hfn)
                              for hx0, hy0, hx1, hy1, hfn in ui["hits"]]

            root.after(30, tick)
        except Exception as e:
            print("tick error:", e)
            root.after(500, tick)

    try:
        root.after(10, tick)
        root.mainloop()
    finally:
        # 退出前把改过的游戏内存都还原(补丁、借行、射速、自动收阳光)
        try:
            pvz.restore_plant_rows()
        except Exception:
            pass
        try:
            pvz.restore_shoot_interval()
        except Exception:
            pass
        try:
            pvz.restore_free_planting()
        except Exception:
            pass
        pvz.restore_auto_collect()
        pvz.close_modern(restore_patches=True)


def main():
    try:
        sys.stdout.reconfigure(encoding="utf-8", errors="replace")
    except Exception:
        pass
    flags = set(a.lower() for a in sys.argv[1:])
    enable_dpi_awareness()
    pvz = PvZ()
    attached = pvz.attach()
    mode = next((a for a in sys.argv[1:] if a in ("--info", "--watch")), "")

    if not attached:
        print("未找到运行中的植物大战僵尸 (popcapgame1/2.exe / PlantsVsZombies.exe)。")
        if mode:
            print("请先通过 Steam 启动游戏并进入关卡。")
            if getattr(sys, "frozen", False) or "--pause" in flags:
                try:
                    input("按回车键退出...")
                except Exception:
                    pass
            return 1
        print("浮窗已启动, 等待游戏启动并进入关卡...")

    if mode == "--info":
        print("进程:", pvz.proc_name, "pid:", pvz.pid)
        st = pvz.state()
        print("状态:", st)
        print("冒险关卡 (PlayerInfo+0x4C):", pvz.get_adventure_level())
        zs = pvz.zombies()
        print("存活僵尸:", len(zs))
        for z in zs:
            print("  #%d %s row=%d x=%.1f y=%.1f phase=%d hp=%d/%d helm=%d shield=%d" % (
                z["index"], z["name"], z["row"], z["x"], z["y"], z["phase"],
                z["hp"], z["hp_max"], z["helm"], z["shield"]))
        ps = pvz.plants()
        print("存活植物:", len(ps))
        for p in ps:
            print("  #%d %s row=%d col=%d x=%d y=%d hp=%d/%d" % (
                p["index"], p["name"], p["row"], p["col"], p["x"], p["y"],
                p["hp"], p["max_hp"]))
        pots = pvz.garden_pots()
        print("花园盆栽:", "读不到存档" if pots is None else "%d 株" % len(pots))
        return 0

    if mode == "--watch":
        try:
            while True:
                st = pvz.state() or {}
                zs = pvz.zombies()
                ps = pvz.plants()
                print("%s sun=%s 僵尸=%d 植物=%d 关卡=%s" % (
                    time.strftime("%H:%M:%S"), st.get("sun"),
                    len(zs), len(ps), pvz.get_adventure_level()))
                time.sleep(1)
        except KeyboardInterrupt:
            return 0

    run_overlay(pvz)
    return 0


def _entry():
    argv = sys.argv
    ensure_admin(argv)
    try:
        rc = main()
    except Exception as exc:
        print("运行出错:", exc)
        rc = 1
    if "--pause" in [a.lower() for a in argv[1:]]:
        try:
            input("按回车键退出...")
        except Exception:
            pass
    return rc


if __name__ == "__main__":
    raise SystemExit(_entry())