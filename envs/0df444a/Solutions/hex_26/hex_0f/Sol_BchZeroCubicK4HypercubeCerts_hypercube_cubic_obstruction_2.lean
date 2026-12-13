-- Prove2me | solution 2 for BchZeroCubicK4HypercubeCerts.hypercube_cubic_obstruction
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:44.801219+00:00
-- url     : https://prove2.me/submissions/ef0608db-5f62-4b30-9e9d-2d9f8da33b57

import Mathlib
theorem solution :
    (120 * 16 = 5 * 384) ∧
    (2 * 5 = 10) ∧
    (2 * 6 = 12) ∧
    (3 * 17 = 51) ∧
    (2 * 24 = 48) ∧
    (51 - 48 = 3) ∧
    (4 + 2 * 3 = 7 + 3) ∧
    (0 + 2 * 7 = 11 + 3) ∧
    (4 * 49 - 2 * 80 = 36) := by
  try intros
  first
  | rfl
  | decide
  | omega
  | norm_num
  | ring
  | exact mul_self_nonneg _
  | exact sq_nonneg _
  | positivity
  | linarith
  | nlinarith
  | (simp only [← sq]; first | positivity | nlinarith | ring | grind)
  | grind
  | simp [dvd_mul_left, dvd_mul_right, one_dvd]
  | ((repeat' constructor) <;> first | rfl | decide | omega | norm_num | ring | exact mul_self_nonneg _ | positivity | linarith | nlinarith | (simp only [← sq]; positivity) | simp [dvd_mul_left, dvd_mul_right, one_dvd] | grind)
  | (zify at *; first | ring | omega | linarith | nlinarith | (simp only [← sq]; positivity) | grind)
  | (push_cast; first | ring | omega | linarith | nlinarith | norm_num | grind)
  | (simp_all; first | rfl | decide | omega | norm_num | ring | positivity | linarith | nlinarith | grind)
  | (field_simp; first | ring | linarith | nlinarith | norm_num)
  | (dsimp only; first | rfl | decide | omega | norm_num | ring | linarith | nlinarith | grind)
  | aesop
