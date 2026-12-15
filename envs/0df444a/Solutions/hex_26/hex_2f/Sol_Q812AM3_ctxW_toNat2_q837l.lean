-- Prove2me | solution 1 for Q812AM3.ctxW_toNat2_q837l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T13:32:33.19803+00:00
-- url     : https://prove2.me/submissions/8934ba5b-d05d-4f30-add7-65c5eb1b8ab6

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
-- module Solutions.Q837L.Q812.AllocMetaV3_ZG
/-!
# q812 `__malloc_alloc_meta` (Brief R): the slow path's `mmap` branch with `ctx.brk = -1`

`slowM`: from `0x100bc10` (`SlowK`'s state) with `avail_meta_areas = 0` and `ctx.brk = -1`:
`pRun`, `mDirect`, `mRun` (the reservation `[x, x + 4096 * 2^(shift+1))` from `ml2_vaRoomGap`),
then `slowTail` with `mArgs p.st x`, `rs' = rs ++ [(x, 2^(shift+1))]`, `NR = [x, x + 4096 * N)`.
-/

open Arm64 ChachaPolyCt Mng Q812Fr2

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

open Q812C (TR upd fsub64 fsub32)
open Q812L2

theorem ctxW_toNat2_q837l_oai {a : BitVec 64} (h : CtxW a) :
    (0x1011240 ≤ a.toNat ∧ a.toNat < 0x1011250) ∨ (0x1011260 ≤ a.toNat ∧ a.toNat < 0x1011268) := by
  unfold CtxW InRange at h
  have e1 : (mallocCtxAddr + 0x28#64 : BitVec 64).toNat = 0x1011240 := rfl
  have e2 : (mallocCtxAddr + 0x48#64 : BitVec 64).toNat = 0x1011260 := rfl
  rw [e1, e2] at h; omega

end Q812AM3
end

theorem solution : type_of% @Q812AM3.ctxW_toNat2_q837l_oai := @Q812AM3.ctxW_toNat2_q837l_oai
