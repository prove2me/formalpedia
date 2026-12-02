-- Prove2me | solution 1 for SquareMaximality.Boundary.horizontalSpanEvenSeries
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:40:52.730917+00:00
-- url     : https://prove2.me/submissions/e3307ae1-a410-4c58-9865-b7ceb6201345

import Definitions.hex_d6.hex_fd.Def_SquareMaximality_Boundary_WalkCharging
import Definitions.hex_23.hex_e4.Def_SquareMaximality_ClosedWalk_Symmetry
import Definitions.hex_4b.hex_68.Def_SquareMaximality_Boundary_SeriesCharging
import Theorems.hex_07.hex_a0.Thm_SquareMaximality_ClosedWalk_centralBinomialEvenSeries
import Theorems.hex_61.hex_cf.Thm_SquareMaximality_ClosedWalk_closedWords_spanX_add_one_sum_even


set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open ClosedWalk
namespace SquareMaximality.Boundary
theorem _root_.solution :
    (∑' a : ℕ,
      ((∑ ω ∈ closedWords (2 * (a + 1)), (spanX ω + 1) : ℕ) : ℝ) /
        ((2 * (a + 1) : ℕ) * (4 : ℝ) ^ (2 * (a + 1)))) =
      Real.log (4 / (1 + Real.sqrt 2)) := by
  calc
    (∑' a : ℕ,
        ((∑ ω ∈ closedWords (2 * (a + 1)), (spanX ω + 1) : ℕ) : ℝ) /
          ((2 * (a + 1) : ℕ) * (4 : ℝ) ^ (2 * (a + 1)))) =
        ∑' a : ℕ,
          (Nat.choose (4 * (a + 1)) (2 * (a + 1)) : ℝ) /
            ((2 * (a + 1) : ℕ) * (4 : ℝ) ^ (2 * (a + 1))) := by
      apply tsum_congr
      intro a
      rw [closedWords_spanX_add_one_sum_even]
      congr 3
      omega
    _ = Real.log (4 / (1 + Real.sqrt 2)) := centralBinomialEvenSeries
end SquareMaximality.Boundary
