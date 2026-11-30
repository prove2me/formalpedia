-- Prove2me | solution 1 for GlobalTheory.abs_eval_iterate_pderiv_homogeneous_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T17:07:43.875224+00:00
-- url     : https://prove2.me/submissions/ba233891-1965-4eab-8eed-db6ae8e9ae69

import Mathlib
import Definitions.hex_93.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedDerivativeHomogeneousBound
import Theorems.hex_14.hex_3d.Thm_GlobalTheory_iterate_pderiv_finset_sum
import Theorems.hex_09.hex_46.Thm_GlobalTheory_abs_eval_iterate_pderiv_monomial_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Finset
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    ∀ (N k n : ℕ) (rr : MvPolynomial (Fin N) ℝ) (i : Fin N) (U : ℝ) (v : Fin N → ℝ),
      rr.IsHomogeneous k → n ≤ k → 0 ≤ U → (∀ a, |v a| ≤ U) →
      |eval v ((pderiv i)^[n] rr)| ≤
        (∑ m ∈ rr.support, |rr.coeff m|) * (k : ℝ) ^ n * U ^ (k - n) := by
  intro N k n rr i U v hr _ hU hv
  conv_lhs => rw [rr.as_sum]
  rw [iterate_pderiv_finset_sum, map_sum, Finset.sum_mul, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm => ?_)
  refine abs_eval_iterate_pderiv_monomial_le m _ i U v ?_ hU hv
  have := hr (mem_support_iff.1 hm)
  rw [← this, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp
end GlobalTheory
