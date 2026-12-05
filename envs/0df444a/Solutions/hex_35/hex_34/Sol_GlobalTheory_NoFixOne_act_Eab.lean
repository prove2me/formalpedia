-- Prove2me | solution 1 for GlobalTheory.NoFixOne.act_Eab
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:58:11.362695+00:00
-- url     : https://prove2.me/submissions/2953b72c-b25f-4a1a-a2c1-c503acd1c102

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_73.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionVanishing
import Theorems.hex_ae.hex_25.Thm_Formalism_BasicNotions_TH_fockAct1_Eab
import Theorems.hex_37.hex_22.Thm_GlobalTheory_NoFixOne_omE_mm
import Theorems.hex_ba.hex_de.Thm_GlobalTheory_NoFixOne_omE_pp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.NoFixOne
open MvPolynomial Formalism.BasicNotions.TH
variable {P Q R S : ℕ}
theorem solution (a b : Fin Q) (g : Pol P Q R S) :
    fockAct1 P Q R S (Eab (Sum.inr a : Ix P Q) (Sum.inr b)) g =
      (∑ x : Fin S, X (Sum.inr a, Sum.inr x) * pderiv (Sum.inr b, Sum.inr x) g)
      - (∑ x : Fin R, X (Sum.inr b, Sum.inl x) * pderiv (Sum.inr a, Sum.inl x) g)
      + (if a = b then (((S : ℂ) - R) / 2) else 0) • g := by
  rw [fockAct1_Eab, LinearMap.sum_apply, Fintype.sum_sum_type]
  simp only [omE_pp, omE_mm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ, ← Nat.cast_smul_eq_nsmul ℂ]
  by_cases h : a = b
  · simp only [h, if_true]; module
  · simp only [h, if_false]; module
