-- Prove2me | solution 3 for BrauerEPRMatching.golden_ratio_d2_upper_r
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:15:04.085322+00:00
-- url     : https://prove2.me/submissions/38d4f5fe-4dfc-46f6-bd1b-3bbbbcd647fb

import Mathlib
theorem solution (r_num r_den : Int) (hr : r_den ≤ 2 * r_num) :
    5 * (2 * (r_den + r_num)) ≤ 6 * (r_den + 3 * r_num) := by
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
