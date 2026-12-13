-- Prove2me | solution 2 for Airr_8SP9QR.ym232_all_sun_one_over_N_matching
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:51.779898+00:00
-- url     : https://prove2.me/submissions/70f62e48-98bf-4eeb-a06f-3ad8d6b0c08e

import Mathlib
theorem solution :
    (11 - 8 = 3 ∧ 11 - 8 * 1 = 3 ∧ 2 * 64 = 128) ∧
    (8 * 2 = 16 ∧ 64 * 2 = 128 ∧ 11 * 1 - 8 * 1 = 3) ∧
    (8 * 3 = 24 ∧ 64 * 3 = 192 ∧ 11 * 3 - 8 * 3 = 9) ∧
    (8 * 4 = 32 ∧ 64 * 4 = 256 ∧ 11 * 4 - 8 * 4 = 12) ∧
    (8 * 6 = 48 ∧ 64 * 6 = 384 ∧ 11 * 6 - 8 * 6 = 18) := by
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
