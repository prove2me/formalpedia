-- Prove2me | solution 1 for GlobalTheory.abs_prod_sub_prod_le_sum_of_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:32:49.214313+00:00
-- url     : https://prove2.me/submissions/f4211e12-fcc9-4bfd-8a80-045d525ffc17

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_92.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialLipschitzCoefficientBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {ι : Type} [DecidableEq ι] (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i, |f i| ≤ 1) (hg : ∀ i, |g i| ≤ 1) :
    |∏ i ∈ s, f i - ∏ i ∈ s, g i| ≤ ∑ i ∈ s, |f i - g i| := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    have hG : |∏ i ∈ s, g i| ≤ 1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_one (fun i _ => abs_nonneg _) (fun i _ => hg i)
    have e : f j * ∏ i ∈ s, f i - g j * ∏ i ∈ s, g i
        = (f j - g j) * ∏ i ∈ s, g i + f j * (∏ i ∈ s, f i - ∏ i ∈ s, g i) := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) hG
    · rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hf j)).trans ih
end GlobalTheory
