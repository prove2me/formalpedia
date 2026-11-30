-- Prove2me | solution 1 for SumDifferenceResults.multiscale_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:41:58.944901+00:00
-- url     : https://prove2.me/submissions/908ec6f0-36bd-4487-8409-629279864c3a

module
public import Definitions.hex_10.hex_d8.Def_SumDifference_ThetaClosedFormBound
public import Definitions.hex_58.hex_1b.Def_SumDifference_Solution
public import Theorems.hex_bc.hex_26.Thm_SumsDifferences_MultiScale_card_sub_pow_le_multiscale


set_option autoImplicit true
@[expose] public section
public section
open Finset Pointwise
open SumDifferenceResults
namespace SumDifferenceResults
theorem _root_.solution {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A B : Finset G} {K lam : ℝ} (hA : A.Nonempty) (hB : B.Nonempty)
    (hK : (#(A + B) : ℝ) ≤ K * #A) (hlam : 1 ≤ lam)
    (hpair : ∀ X ⊆ A, (#(X - B) : ℝ) ≤ (#(X + B) : ℝ) ^ lam) (J : ℕ) :
    (#(A - B) : ℝ) ^ J ≤
      (#(A + B) : ℝ) ^ J * (K ^ (2 * 4 ^ J) * #A) ^ (1 + J * (1 - 1 / lam)) := by
  have hp : ∀ X ⊆ A, (#(X - B) : ℝ) ≤ (1 : ℝ) * (#(X + B) : ℝ) ^ lam := by
    simpa only [one_mul] using hpair
  simpa using
    (SumsDifferences.MultiScale.card_sub_pow_le_multiscale
      (C := 1) hA hB hK hlam (by norm_num) hp J)
end SumDifferenceResults
