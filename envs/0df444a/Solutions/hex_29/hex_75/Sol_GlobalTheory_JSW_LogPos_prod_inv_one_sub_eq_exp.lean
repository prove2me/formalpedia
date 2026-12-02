-- Prove2me | solution 1 for GlobalTheory.JSW.LogPos.prod_inv_one_sub_eq_exp
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-01T23:38:43.59267+00:00
-- url     : https://prove2.me/submissions/67012648-c391-43cc-84cf-c9b2acb75863

import Definitions.hex_36.hex_71.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnrOutside
import Definitions.hex_41.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMaxLocLConjBound
import Mathlib
import Mathlib.Tactic
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.LogPos
theorem _root_.solution (S : Multiset ℂ) (h : ∀ w ∈ S, ‖w‖ < 1) :
    (S.map fun w => (1 - w)⁻¹).prod = exp (S.map fun w => -log (1 - w)).sum  := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    have ha : 1 - a ≠ 0 := by
      intro h0
      have h1 := h a (Multiset.mem_cons_self a t)
      have : a = 1 := by linear_combination -h0
      rw [this] at h1; simp at h1
    have ht : ∀ w ∈ t, ‖w‖ < 1 := fun w hw => h w (Multiset.mem_cons_of_mem hw)
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons, Complex.exp_add, ← ih ht,
      Complex.exp_neg, Complex.exp_log ha]

