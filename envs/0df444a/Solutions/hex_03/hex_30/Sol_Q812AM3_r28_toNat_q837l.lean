-- Prove2me | solution 1 for Q812AM3.r28_toNat_q837l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T13:33:39.138211+00:00
-- url     : https://prove2.me/submissions/1e4f92b7-5f65-4fbd-95a3-e1c24e3e777b

import Std.Tactic.BVDecide
import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_65.hex_eb.Def_ChachaPolyCt_MInvZ_v2
import Definitions.hex_c0.hex_5b.Def_ChachaPolyCt_MInv_v2
import Definitions.hex_6f.hex_48.Def_ChachaPolyCt_MInv_v3
import Definitions.hex_2f.hex_0b.Def_ChachaPolyCt_MInv_v4
import Definitions.hex_55.hex_5d.Def_ChachaPolyCt_ML2
import Definitions.hex_80.hex_40.Def_Q837L000

section
-- module Solutions.Q837L.Q812.AllocMetaV3_ZL
/-!
# q812 `__malloc_alloc_meta` (Brief R): the `brk` success tail

`b2Ok`: at `0x100bd28` after a successful `brk(C + 4096)` (`C = ctx.brk = brkCur`): `x1 = ctx`,
`x0 = 4096 >> 12 = 1`, `ctx.avail_meta_area_count := 1`, `ctx.brk := C + 4096`, `b 0x100bdcc`,
then `slowTail` with the new page `C` (`bArgs`), the reservations unchanged and `NR = [C, C + 4096)`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR upd fsub64 fsub32)
open Q812L2
open Q812CF4 (Ag ML )

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds upd
  Q772.ldVal Mem.readSized

theorem r28_toNat_q837l_oai {a : BitVec 64} (h : R28 a) : 0x1011240 ≤ a.toNat ∧ a.toNat < 0x1011248 := by
  unfold R28 InRange at h
  have e : (mallocCtxAddr + 0x28#64 : BitVec 64).toNat = 0x1011240 := rfl
  rw [e] at h; omega

end Q812AM3
end

theorem solution : type_of% @Q812AM3.r28_toNat_q837l_oai := @Q812AM3.r28_toNat_q837l_oai
