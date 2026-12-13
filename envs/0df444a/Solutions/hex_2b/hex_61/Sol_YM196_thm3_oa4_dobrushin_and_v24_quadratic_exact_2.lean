-- Prove2me | solution 2 for YM196.thm3_oa4_dobrushin_and_v24_quadratic_exact
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:17:00.156561+00:00
-- url     : https://prove2.me/submissions/b0a1a928-5339-4296-9097-7f5fd3293ccd

import Mathlib
theorem solution :
    (8 * 44 + 16 * 6 + 7 = 455) ∧
    (455 = 5 * 91) ∧
    (4 * 44 + 16 * 6 + 14 = 286) ∧
    (455 + 2 * 286 = 1027) ∧
    (44 * 16 + 6 * 16 + 7 = 807) ∧
    (807 = 3 * 269) ∧
    (286 * 120 + 91 * 600 = 88920) ∧
    (4 * 44 * 2833 + 8 * 6 * 2833 + 8 * 6 * 3544 + 16 * 7 * 2833 / 16 + 16 * 7 * 3584 / 16
      = 4 * 44 * 2833 + 8 * 6 * 2833 + 8 * 6 * 3544 + 7 * 2833 + 7 * 3584) ∧
    (4 * 44 * 2833 + 8 * 6 * 2833 + 8 * 6 * 3544 + 7 * 2833 + 7 * 3584 = 849623) ∧
    (849623 + 88920 * 58 < 1800 * 58 * 58) ∧
    (15 * 58 < 1027) := by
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
