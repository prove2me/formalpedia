-- Prove2me | solution 3 for BohrBochnerOpticalBloch.thm12_bochner_qudit_ceiling_values
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:31.206391+00:00
-- url     : https://prove2.me/submissions/cfdd7607-aa2b-47b7-b986-829f8543c022

import Mathlib
theorem solution :
    (3 * (3 - 1) = (6 : Int)) /\ (6 < 3 * 3 - 2) /\
    (4 * (4 - 1) = (12 : Int)) /\ (12 < 4 * 4 - 2) /\
    (5 * (5 - 1) = (20 : Int)) /\ (20 < 5 * 5 - 2) := by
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
