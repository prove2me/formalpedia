-- Prove2me | solution 1 for GlobalTheory.UnipRead.r1cond_of_unip
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:23:23.698615+00:00
-- url     : https://prove2.me/submissions/cb584dc9-1e15-4ab4-8c56-9e2274203077

import Mathlib
import Definitions.hex_0d.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExtXCastAdd
import Definitions.hex_79.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RootExchangeUnipotentHaarAndModulus
import Definitions.hex_62.hex_14.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SimpleSumRowCol
import Definitions.hex_10.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemN1IffLocalHom
import Theorems.hex_a5.hex_b0.Thm_GlobalTheory_UnipRead_apply_eq_sum
import Theorems.hex_67.hex_72.Thm_GlobalTheory_UnipRead_col
import Theorems.hex_ea.hex_57.Thm_GlobalTheory_UnipRead_one_le_lv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.VolBridge
noncomputable section
open GlobalTheory GlobalTheory.UnipRead
variable {E : Type} [Field E] {M c : ℕ}
theorem solution {x : (Fin (M + c) → E) ≃ₗ[E] (Fin (M + c) → E)} (hU : Unip x) : Loc.R1cond E M c x := by
  refine ⟨fun i w hw l hl => ?_, ?_, fun i l hl => ?_⟩
  · rw [apply_eq_sum]
    refine Finset.sum_eq_zero fun v _ => ?_
    by_cases hv : v.1 < M + i
    · have hl' : ¬ l.1 < M + i := hl
      rw [hU l v (by unfold lv; split_ifs <;> omega), if_neg (by intro h; subst h; exact hl' hv), mul_zero]
    · rw [hw v hv, zero_mul]
  · ext l
    exact col hU M l (by have := one_le_lv M l.1; unfold lv at this ⊢; simp; omega)
  · have hl' : ¬ l.1 < M + i := hl
    show x _ l - _ = 0
    rw [col hU (M + i) l (by unfold lv; split_ifs <;> omega), sub_self]
