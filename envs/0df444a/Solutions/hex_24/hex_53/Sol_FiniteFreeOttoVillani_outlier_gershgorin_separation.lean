-- Prove2me | solution 1 for FiniteFreeOttoVillani.outlier_gershgorin_separation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:03:15.760102+00:00
-- url     : https://prove2.me/submissions/86ae65e8-818b-4406-b167-af394990c868

import Theorems.hex_50.hex_2d.Thm_FiniteFreeOttoVillani_sq_nonneg

open FiniteFreeOttoVillani

theorem solution (d : Int) :
    0 < 7 * (d * d) - 36 * d + 72 := by
  have hsq : 0 ≤ (7 * d - 18) * (7 * d - 18) := sq_nonneg (7 * d - 18)
  have hid : (7 * d - 18) * (7 * d - 18) + 180 = 7 * (7 * (d * d) - 36 * d + 72) := by
    simp only [Int.sub_mul, Int.mul_sub, Int.mul_add]
    have h1 : 7 * d * (7 * d) = 49 * (d * d) := by
      rw [Int.mul_assoc 7 d (7 * d), ← Int.mul_assoc d 7 d, Int.mul_comm d 7,
          Int.mul_assoc 7 d d, ← Int.mul_assoc 7 7 (d * d)]
      rfl
    rw [h1]
    omega
  omega
