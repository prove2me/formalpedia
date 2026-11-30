-- Prove2me | solution 1 for V7.Stage4AboveTwo.aboveMixedResidual_lower
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:00:41.388935+00:00
-- url     : https://prove2.me/submissions/addd0610-bce3-4779-97a1-e801357dd11f

import Definitions.hex_2d.hex_d3.Def_V7_Proofs_Stage4AboveTwo_Identity
import Definitions.hex_89.hex_91.Def_V7_Proofs_Stage4AboveTwo_PrimalResidual
import Theorems.hex_ff.hex_c9.Thm_V7_Stage4AboveTwo_mixedVectorResidual_lower

set_option autoImplicit true
open V7 V7.Stage4AboveTwo
namespace V7.Stage4AboveTwo
theorem _root_.solution (p : ℝ) (hp : 2 < p) (n : ℕ)
    (u dw : ScalarSeq) (A B : VectorSeq d)
    (hu : ∀ k < n, 0 < u k) (hdw : ∀ k < n, 0 ≤ dw k) :
    aboveMixedResidual p n u dw A B ≥ -aboveErrorSum p n u dw := by
  unfold aboveMixedResidual aboveErrorSum
  have hsum :
      (∑ k ∈ Finset.range n,
          (-(aboveErrorConstant p *
            ((dw k) ^ (2 : ℕ) / u k) ^ (aboveErrorPower p)))) ≤
        (∑ k ∈ Finset.range n,
          ((u k / 2) *
              (lpNorm (conjugateExponent p) (A k - A (k + 1))) ^ (2 : ℕ) +
            aboveUniformConstant p *
              (lpNorm p (B k - B (k + 1))) ^ p +
            dw k * pairing (A k - A (k + 1)) (B k - B (k + 1)))) := by
    apply Finset.sum_le_sum
    intro k hk
    exact mixedVectorResidual_lower hp (hu k (Finset.mem_range.mp hk))
      (hdw k (Finset.mem_range.mp hk))
      (A k - A (k + 1)) (B k - B (k + 1))
  rw [Finset.mul_sum]
  rw [← Finset.sum_neg_distrib]
  exact hsum
end V7.Stage4AboveTwo
