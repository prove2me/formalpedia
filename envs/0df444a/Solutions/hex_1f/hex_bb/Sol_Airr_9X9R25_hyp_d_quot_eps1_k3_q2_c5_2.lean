-- Prove2me | solution 2 for Airr_9X9R25.hyp_d_quot_eps1_k3_q2_c5
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:14:43.021096+00:00
-- url     : https://prove2.me/submissions/b0af00d8-846c-452b-82dc-223de31b0bf2

import Mathlib
theorem solution :
    (3 - 1 : Int) * (2 * (2 ^ 2 * 5) - 2 - (3 * 2 + 2)) = 3 * (2 ^ 2 * 5) := by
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
