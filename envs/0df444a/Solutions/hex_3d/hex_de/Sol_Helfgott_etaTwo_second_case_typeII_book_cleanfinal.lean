-- Prove2me | solution 1 for Helfgott.etaTwo_second_case_typeII_book_cleanfinal
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-14T13:04:31.06682+00:00
-- url     : https://prove2.me/submissions/eb281bb3-a879-4982-8e84-2c3b22b6aaf0

import Mathlib
import Theorems.hex_c4.hex_92.Thm_Helfgott_etaTwo_second_case_typeII_a1_book_finalw
import Theorems.hex_32.hex_62.Thm_Helfgott_etaTwo_second_case_typeII_a2_book_v12
import Theorems.hex_81.hex_c7.Thm_Helfgott_etaTwo_second_case_typeII_b_book_finalw
open MeasureTheory
open Real
open scoped BigOperators Classical
theorem solution (z δ : ℝ) (a : ℤ) (q : ℕ) (α : AddCircle (1 : ℝ))
    (hz : 2.16e20 ≤ z)
    (happrox : α + α = (((a : ℝ) / (q : ℝ) + δ / z : ℝ) : AddCircle (1 : ℝ)))
    (hq1 : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hqQ : (q : ℝ) ≤ z ^ (2 / 3 : ℝ) / 349)
    (hδ : |δ / z| ≤ 1 / ((q : ℝ) * (z ^ (2 / 3 : ℝ) / 349)))
    (hcase : (z ^ (1 / 3 : ℝ) / 6 < (q : ℝ)) ∨
      ((q : ℝ) ≤ z ^ (1 / 3 : ℝ) / 6 ∧ 8 < |δ| ∧ 8 * (z ^ (1 / 3 : ℝ) / 6) < |δ| * (q : ℝ))) :
    ‖Helfgott.typeII α z (Nat.floor (1225 * z ^ (1 / 3 : ℝ))) (Nat.floor (z ^ (1 / 3 : ℝ) / 3))‖ ≤
      1.413 * (Real.log (z ^ (1 / 3 : ℝ)) * √(Real.log (z ^ (1 / 3 : ℝ)))) *
        ((z ^ (1 / 3 : ℝ)) ^ 2 * √(z ^ (1 / 3 : ℝ))) := by
  rcases hcase with hqa | hB
  · by_cases h16 : 16 * (q : ℝ) ≤ z / (Nat.floor (1225 * z ^ (1 / 3 : ℝ)) : ℝ)
    · exact Helfgott.etaTwo_second_case_typeII_a1_book_finalw z δ a q α hz happrox hq1 hcop hqQ hδ hqa h16
    · have h16' : z / (Nat.floor (1225 * z ^ (1 / 3 : ℝ)) : ℝ) < 16 * (q : ℝ) := lt_of_not_ge h16
      exact Helfgott.etaTwo_second_case_typeII_a2_book_v12 z δ a q α hz happrox hq1 hcop hqQ hδ hqa h16'
  · exact Helfgott.etaTwo_second_case_typeII_b_book_finalw z δ a q α hz happrox hq1 hcop hqQ hδ hB
