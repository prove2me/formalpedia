-- Prove2me | solution 1 for GlobalTheory.Harm.colLie_diag_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T20:48:02.161587+00:00
-- url     : https://prove2.me/submissions/810febcd-f2ab-4cb3-bde5-618eb04ea873

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_a5.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SumSmulMemOfSumZpowSmulMem
import Theorems.hex_9c.hex_6f.Thm_GlobalTheory_Harm_colDer_X_xVar
import Theorems.hex_69.hex_5f.Thm_GlobalTheory_Harm_colDer_X_yVar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix
open GlobalTheory GlobalTheory.Harm
variable {R : Type*} [CommRing R] {T : Type*} {p q : ℕ} {κ : Type*}
namespace GlobalTheory.Harm
theorem _root_.solution [DecidableEq T] [DecidableEq κ] (t t' : T) (i k l : κ) :
    colLie R p q t i i * colLie R p q t' k l - colLie R p q t' k l * colLie R p q t i i =
      (if t = t' then ((if i = k then 1 else 0) - (if i = l then 1 else 0) : R) else 0) •
        colLie R p q t' k l := by
  have : ⁅colDer R p q t i i, colDer R p q t' k l⁆ =
      (if t = t' then ((if i = k then 1 else 0) - (if i = l then 1 else 0) : R) else 0) •
        colDer R p q t' k l := by
    refine MvPolynomial.derivation_ext fun ⟨s, r, j⟩ => ?_
    rw [Derivation.commutator_apply, Derivation.smul_apply]
    rcases r with a | b
    · simp only [colDer_X_xVar, apply_ite (colDer R p q t i i), apply_ite (colDer R p q t' k l),
        map_zero]
      by_cases h1 : s = t' ∧ j = l
      · obtain ⟨rfl, rfl⟩ := h1
        by_cases h2 : s = t
        · subst h2
          by_cases h3 : i = k <;> by_cases h4 : i = j <;> simp [h3, h4, eq_comm, sub_smul] <;>
            (try split_ifs) <;> simp_all
        · simp [h2, Ne.symm h2]
      · simp only [if_neg h1, smul_zero, zero_sub, neg_eq_zero]
        split_ifs with h2 h3
        · exact absurd ⟨h2.1.trans h3.1, h2.2.trans h3.2⟩ h1
        · rfl
        · rfl
    · simp only [colDer_X_yVar, apply_ite (colDer R p q t i i), apply_ite (colDer R p q t' k l),
        map_zero, map_neg]
      by_cases h1 : s = t' ∧ j = k
      · obtain ⟨rfl, rfl⟩ := h1
        by_cases h2 : s = t
        · subst h2
          by_cases h3 : i = l <;> by_cases h4 : i = j <;> simp [h3, h4, eq_comm, sub_smul] <;>
            (try split_ifs) <;> simp_all
        · simp [h2, Ne.symm h2]
      · simp only [if_neg h1, smul_zero, zero_sub, neg_eq_zero]
        split_ifs with h2 h3
        · exact absurd ⟨h2.1.trans h3.1, h2.2.trans h3.2⟩ h1
        · simp
        · rfl
  refine LinearMap.ext fun P => ?_
  have := DFunLike.congr_fun this P
  rw [Derivation.commutator_apply] at this
  exact this
end GlobalTheory.Harm
