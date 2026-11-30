-- Prove2me | solution 1 for SumDifferenceResults.transfer_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T05:17:15.055416+00:00
-- url     : https://prove2.me/submissions/c4e33e18-42e4-4cce-8b51-08255618f73a

module
public import Definitions.hex_10.hex_d8.Def_SumDifference_ThetaClosedFormBound
public import Definitions.hex_58.hex_1b.Def_SumDifference_Solution
public import Theorems.hex_88.hex_e4.Thm_SumsDifferences_theta_le_of_pair_ceiling


set_option autoImplicit true
@[expose] public section
public section
open Finset Pointwise
open SumDifferenceResults
namespace SumDifferenceResults
theorem _root_.solution {lam : ℝ}
    (hpair : ∀ X Y : Finset ℤ, (#(X - Y) : ℝ) ≤ (#(X + Y) : ℝ) ^ lam) :
    theta ≤ 2 - 1 / lam := by
  change SumsDifferences.theta ≤ 2 - 1 / lam
  exact SumsDifferences.theta_le_of_pair_ceiling hpair
end SumDifferenceResults
