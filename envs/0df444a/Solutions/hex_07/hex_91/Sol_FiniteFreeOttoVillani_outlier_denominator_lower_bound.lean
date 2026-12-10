-- Prove2me | solution 1 for FiniteFreeOttoVillani.outlier_denominator_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:03:32.253306+00:00
-- url     : https://prove2.me/submissions/a40c9743-6316-429b-bdb2-445ff77f48cd

import Theorems.hex_50.hex_2d.Thm_FiniteFreeOttoVillani_sq_nonneg

open FiniteFreeOttoVillani

theorem solution (d : Int) (hd : 12 ≤ d) :
    0 < 5 * (d * d) - 54 * d + 216 := by
  have hsq : 0 ≤ (d - 12) * (d - 12) := sq_nonneg (d - 12)
  have hid : 5 * (d * d) - 54 * d + 216
      = 5 * ((d - 12) * (d - 12)) + 66 * (d - 12) + 288 := by
    simp only [Int.sub_mul, Int.mul_sub]
    omega
  omega
