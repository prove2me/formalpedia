-- Prove2me | solution 1 for Helfgott.etaTwo_second_case_typeII_book
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-13T04:48:08.649289+00:00
-- url     : https://prove2.me/submissions/062acd82-739e-48bd-a3c8-13a07d3d8183
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_7a.hex_59.Def_Helfgott_MinorTotalNumerics
import Definitions.hex_d1.hex_ab.Def_Helfgott_MinorArcTypeSums
import Theorems.hex_39.hex_15.Thm_Helfgott_ramare_moebius_book
import Theorems.hex_a1.hex_9f.Thm_Helfgott_etaTwo_second_case_typeII_a1_book
import Theorems.hex_f1.hex_d4.Thm_Helfgott_etaTwo_second_case_typeII_a2_book
import Theorems.hex_91.hex_8c.Thm_Helfgott_etaTwo_second_case_typeII_b_book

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
    · exact Helfgott.etaTwo_second_case_typeII_a1_book z δ a q α hz happrox hq1 hcop hqQ hδ hqa h16
    · have h16' : z / (Nat.floor (1225 * z ^ (1 / 3 : ℝ)) : ℝ) < 16 * (q : ℝ) := lt_of_not_ge h16
      exact Helfgott.etaTwo_second_case_typeII_a2_book z δ a q α hz happrox hq1 hcop hqQ hδ hqa h16'
  · exact Helfgott.etaTwo_second_case_typeII_b_book z δ a q α hz happrox hq1 hcop hqQ hδ hB
