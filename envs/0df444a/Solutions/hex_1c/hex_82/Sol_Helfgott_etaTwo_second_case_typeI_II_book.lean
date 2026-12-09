-- Prove2me | solution 1 for Helfgott.etaTwo_second_case_typeI_II_book
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-09T04:54:34.87909+00:00
-- url     : https://prove2.me/submissions/171045cc-af20-4888-81e3-41f166b214be
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_7a.hex_59.Def_Helfgott_MinorTotalNumerics
import Definitions.hex_d1.hex_ab.Def_Helfgott_MinorArcTypeSums
import Theorems.hex_22.hex_dd.Thm_Helfgott_etaTwo_second_case_typeI_book
import Theorems.hex_3b.hex_32.Thm_Helfgott_etaTwo_second_case_typeII_book
import Theorems.hex_50.hex_01.Thm_Helfgott_etaTwo_second_case_norm_S_le_parts_book

open Real

open Helfgott

set_option maxHeartbeats 1000000 in
theorem solution (z δ : ℝ) (a : ℤ) (q : ℕ) (α : AddCircle (1 : ℝ))
    (hz : 2.16e20 ≤ z)
    (happrox : α + α = (((a : ℝ) / (q : ℝ) + δ / z : ℝ) : AddCircle (1 : ℝ)))
    (hq1 : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (hqQ : (q : ℝ) ≤ z ^ (2 / 3 : ℝ) / 349)
    (hδ : |δ / z| ≤ 1 / ((q : ℝ) * (z ^ (2 / 3 : ℝ) / 349)))
    (hcase : (z ^ (1 / 3 : ℝ) / 6 < (q : ℝ)) ∨
      ((q : ℝ) ≤ z ^ (1 / 3 : ℝ) / 6 ∧ 8 < |δ| ∧ 8 * (z ^ (1 / 3 : ℝ) / 6) < |δ| * (q : ℝ))) :
    ‖coordinatedExpSum etaTwo z α‖ ≤
      (0.0717 * Real.log (z ^ (1 / 3 : ℝ)) ^ 2 + 3199.9 * Real.log (z ^ (1 / 3 : ℝ)) + 8471.0) *
          (z ^ (1 / 3 : ℝ)) ^ 2 +
        1.413 * (Real.log (z ^ (1 / 3 : ℝ)) * √(Real.log (z ^ (1 / 3 : ℝ)))) *
          ((z ^ (1 / 3 : ℝ)) ^ 2 * √(z ^ (1 / 3 : ℝ))) +
        3 * (3 * Real.log (z ^ (1 / 3 : ℝ))) := by
  have hz0 : 0 < z := by linarith
  have hx1 : (1 : ℝ) ≤ z := by linarith
  have hT0 : 0 < z ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hz0 _
  have hzT : (z ^ (1 / 3 : ℝ)) ^ 3 = z := by
    have h := Real.rpow_inv_natCast_pow (x := z) hz0.le (n := 3) (by norm_num)
    rw [show (1 / 3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ by norm_num]
    exact h
  have hlogz : Real.log z = 3 * Real.log (z ^ (1 / 3 : ℝ)) := by
    have h1 : Real.log ((z ^ (1 / 3 : ℝ)) ^ 3) = 3 * Real.log (z ^ (1 / 3 : ℝ)) := by
      rw [Real.log_pow]; ring
    simpa only [hzT] using h1
  have h82 : (8 : ℝ) ^ (1 / 3 : ℝ) = 2 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← Real.rpow_natCast (2 : ℝ) 3,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hT2 : 2 ≤ z ^ (1 / 3 : ℝ) := by
    rw [← h82]
    exact Real.rpow_le_rpow (by norm_num) (by linarith : (8 : ℝ) ≤ z) (by norm_num)
  have hV4 : ((Nat.floor (z ^ (1 / 3 : ℝ) / 3) : ℕ) : ℝ) ≤ z / 4 := by
    have h1 : ((Nat.floor (z ^ (1 / 3 : ℝ) / 3) : ℕ) : ℝ) ≤ z ^ (1 / 3 : ℝ) / 3 :=
      Nat.floor_le (by positivity)
    have h2 : z ^ (1 / 3 : ℝ) / 3 ≤ z / 4 := by
      rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
      nlinarith [hzT, hT2, hT0, mul_nonneg hT0.le hT0.le, sq_nonneg (z ^ (1 / 3 : ℝ))]
    linarith
  have hsplit := etaTwo_second_case_norm_S_le_parts_book α z
    (Nat.floor (1225 * z ^ (1 / 3 : ℝ))) (Nat.floor (z ^ (1 / 3 : ℝ) / 3)) hx1 hV4
  have hI := etaTwo_second_case_typeI_book z δ a q α hz happrox hq1 hcop hqQ hδ hcase
  have hII := etaTwo_second_case_typeII_book z δ a q α hz happrox hq1 hcop hqQ hδ hcase
  linarith
