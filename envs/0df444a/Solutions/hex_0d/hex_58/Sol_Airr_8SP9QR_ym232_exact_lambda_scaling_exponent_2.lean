-- Prove2me | solution 2 for Airr_8SP9QR.ym232_exact_lambda_scaling_exponent
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:37.817823+00:00
-- url     : https://prove2.me/submissions/bd6c6f2d-40d3-4c4a-9a0d-0a48b3f1bcf0

import Mathlib
theorem solution :
    (24 * 3 = 72 ∧ 11 * 64 = 704 ∧ 72 = 8 * 9 ∧ 704 = 8 * 88) ∧
    (88 * 4 = 352 ∧ 88 * 9 = 792 ∧ 88 * 16 = 1408 ∧ 88 * 36 = 3168) ∧
    (9 * 9 - 9 * 4 = 45 ∧ 5 * 9 = 45) := by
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
