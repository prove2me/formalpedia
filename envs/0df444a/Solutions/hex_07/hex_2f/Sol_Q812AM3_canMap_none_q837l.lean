-- Prove2me | solution 1 for Q812AM3.canMap_none_q837l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-15T13:30:41.740818+00:00
-- url     : https://prove2.me/submissions/3767a905-36b7-4632-867b-ff1cc11a16f7

import Std.Tactic.BVDecide
import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_65.hex_eb.Def_ChachaPolyCt_MInvZ_v2
import Definitions.hex_c0.hex_5b.Def_ChachaPolyCt_MInv_v2
import Definitions.hex_6f.hex_48.Def_ChachaPolyCt_MInv_v3
import Definitions.hex_2f.hex_0b.Def_ChachaPolyCt_MInv_v4
import Definitions.hex_55.hex_5d.Def_ChachaPolyCt_ML2

section
-- module Solutions.Q837L.Q812.AllocMetaV3_ZL
/-!
# q812 `__malloc_alloc_meta` (Brief R): the `brk` success tail

`b2Ok`: at `0x100bd28` after a successful `brk(C + 4096)` (`C = ctx.brk = brkCur`): `x1 = ctx`,
`x0 = 4096 >> 12 = 1`, `ctx.avail_meta_area_count := 1`, `ctx.brk := C + 4096`, `b 0x100bdcc`,
then `slowTail` with the new page `C` (`bArgs`), the reservations unchanged and `NR = [C, C + 4096)`.
-/

open Arm64 ChachaPolyCt Mng

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Q812AM3

attribute [local simp] execInstPure evalLogical evalAddSub evalBitfield evalAddrMode extendVal
  shiftVal shift32 shift64 CpuState.readReg CpuState.readReg32 CpuState.readReg64 CpuState.writeReg
  CpuState.writeReg64 CpuState.setPState CpuState.advancePC CpuState.setPC ConditionHolds Mem.readSized

theorem allPerm_get {m : Memory} {p : Option Perm → Bool} :
    ∀ (n : Nat) (a : BitVec 64), m.allPerm p a n = true →
      ∀ i, i < n → p (m.perm (a + BitVec.ofNat 64 i)) = true
  | 0, _, _, i, hi => absurd hi (by omega)
  | n + 1, a, h, i, hi => by
    simp only [Mem.allPerm, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ i =>
      have := allPerm_get n _ h.2 i (by omega)
      rwa [show a + 1#64 + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (i + 1) by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega] at this

theorem canMap_none_q837l_oai {m : Memory} {a : BitVec 64} {n : Nat} (h : m.canMap a n = true) {i : Nat}
    (hi : i < n) : m.perm (a + BitVec.ofNat 64 i) = none := by
  have := allPerm_get n a h i hi
  cases hp : m.perm (a + BitVec.ofNat 64 i) with
  | none => rfl
  | some q => rw [hp] at this; simp at this

end Q812AM3
end

theorem solution : type_of% @Q812AM3.canMap_none_q837l_oai := @Q812AM3.canMap_none_q837l_oai
