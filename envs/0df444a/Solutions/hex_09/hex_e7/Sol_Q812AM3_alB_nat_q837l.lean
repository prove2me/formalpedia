-- Prove2me | solution 1 for Q812AM3.alB_nat_q837l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T13:31:41.442263+00:00
-- url     : https://prove2.me/submissions/8350adc8-05cb-49a0-8ad3-893a1c3095ab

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
-- module Solutions.Q837L.Q812.AllocMetaV3_ZO
/-!
# q812 `__malloc_alloc_meta` (Brief R): the first `brk` area (`ctx.brk = 0`)

`b1Run`: from `0x100bc34` with `ctx.brk = 0` (`ldr`, `cmn`/`b.eq` not taken, `cbz` taken): `brk(0)`
returns the break `S` (= its start), `B0 = alB S` rounds it up to a page, `ctx.brk := B0`,
`brk(B0 + 8192)`, `cmp`/`b.ne`:
* failure (`HF`): the tail at `0x100bc5c` as in `b2Run` (`ctx.brk := -1`), at `0x100bc70`;
* success (`HS`): `ldr x0, [x1, #0x398]` (= `B0`), `x21 = B0 + 4096`, the `mmap` arguments
  `(B0, 4096, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED, -1, 0)` and `bl mmap`, at
  `0x100d114` with `[B0, B0 + 8192)` mapped zero-filled read-write.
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

theorem alB_nat_q837l_oai (S : BitVec 64) :
    (alB S).toNat = ((2 ^ 64 - S.toNat) % 2 ^ 64 % 4096 + S.toNat) % 2 ^ 64 := by
  unfold alB
  rw [BitVec.toNat_add, BitVec.toNat_and, BitVec.toNat_neg]
  have : (4095#64 : BitVec 64).toNat = 2 ^ 12 - 1 := rfl
  rw [this, Nat.and_two_pow_sub_one_eq_mod]

end Q812AM3
end

theorem solution : type_of% @Q812AM3.alB_nat_q837l_oai := @Q812AM3.alB_nat_q837l_oai
