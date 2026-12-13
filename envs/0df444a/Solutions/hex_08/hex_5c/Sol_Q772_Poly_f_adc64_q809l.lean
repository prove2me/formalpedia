-- Prove2me | solution 1 for Q772.Poly.f_adc64_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:35:44.476368+00:00
-- url     : https://prove2.me/submissions/d2d89731-6b0a-4946-b851-8a71d74fb7be

import Mathlib.Tactic.ClearExcept
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_f1.hex_3a.Def_ChachaPolyCt_Ctx
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_bc.hex_7f.Def_Poly1305Boringssl_Rfc8439
import Definitions.hex_ca.hex_f1.Def_Q809L000
import Theorems.hex_e8.hex_f7.Thm_Q772_Poly_r64_q809l

section
-- module Solutions.Q809L.Q772.PolyStep
/-!
# q772 Poly1305: symbolic execution in a canonical state form
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

/-! ## Register instructions

Each is stated as a new value of one register. -/

section
variable (E : State) (V : Vw) (pc pc' : BitVec 64) (d n m : BitVec 5)

theorem w64 (x : BitVec 64) (h : (d == 31#5) = false) (hpc : pc' = pc + 4#64) :
    ((mk E V pc).writeReg .W64 (.gpr d) x).advancePC = mk E (setR V d x) pc' := by
  subst hpc
  simp only [CpuState.writeReg, CpuState.writeReg64, h, Bool.false_eq_true, if_false]
  rfl

end

/-! ## Memory instructions with a general-purpose base register (not `sp`) -/

end Q772.Poly
end

section
-- module Solutions.Q809L.Q772.PolyMul
/-!
# q772 Poly1305: the multiply-and-reduce segment `0x1006410 … 0x10064d4` of `poly1305_update`
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

variable {k : State → State} {s₀ : Bool → State} {Q : (Bool → State) → Prop}

/-! ## Register values -/

theorem sem_of {i : Instr} {V W : Vw} {pc : BitVec 64}
    (h : execInstPure i (mk default V 0#64) = mk default W pc) : sem i V = W := by
  unfold sem
  rw [h]
  rfl

/-! ## Loads -/

/-! ## The segment -/

end Q772.Poly
end

section
-- module Solutions.Q809L.Q772.PolyFinS
/-!
# q772 Poly1305: `sem` lemmas for the instructions of the final reduction
-/

open Arm64 ChachaPolyCt

set_option maxRecDepth 100000

namespace Q772.Poly

theorem f_adc64_q809l_oai (V : Vw) (d n m : BitVec 5) (hd : (d == 31#5) = false) (hn : (n == 31#5) = false)
    (hm : (m == 31#5) = false) :
    sem (.addSubCarry .W64 .ADD (.gpr d) (.gpr n) (.gpr m)) V
      = setR V d (V.r n + V.r m + (if V.ps.c then 1#64 else 0#64)) := by
  refine sem_of (pc := 4#64) ?_
  have a : ∀ (x y : BitVec 64) (c : Bool),
      (AddWithCarry64 x y c).1 = x + y + (if c then 1#64 else 0#64) := by
    intro x y c
    unfold AddWithCarry64
    apply BitVec.eq_of_toNat_eq
    have := x.isLt; have := y.isLt
    cases c <;> simp only [Bool.false_eq_true, if_false, if_true, BitVec.truncate_eq_setWidth,
      BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat] <;> omega
  have c : (mk default V 0#64).pstate.c = V.ps.c := rfl
  simp only [execInstPure, execAddSubCarry, r64_q809l _ _ _ n hn, r64_q809l _ _ _ m hm, evalAddSub, c,
    Bool.false_eq_true, if_false, a]
  exact w64 default V 0#64 4#64 d _ hd rfl

end Q772.Poly
end

theorem solution : type_of% @Q772.Poly.f_adc64_q809l_oai := @Q772.Poly.f_adc64_q809l_oai
