-- Prove2me | solution 2 for Airr_8Y0B2W.isoperimetric_filling_and_table_counts
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:58.493245+00:00
-- url     : https://prove2.me/submissions/433f0cb9-60ef-42c1-ac26-a60c1a044d59

import Mathlib
theorem solution :
    -- Z4 cyclic-reduction A_max(l) = l*(l-2)/8 at l=4,6,8: 1, 3, 6
    -- D4 cyclic-reduction A_max(l) = l^2 - 3*l + 2 - (l%2) at l=3,5,6: 1, 11, 20
    -- Table row count: 8 + 8 + 8 = 24
    (4 * 2 / 8 = 1) ∧ (6 * 4 / 8 = 3) ∧ (8 * 6 / 8 = 6) ∧
    (3 * 3 - 3 * 3 + 2 - 1 = 1) ∧ (5 * 5 - 3 * 5 + 2 - 1 = 11) ∧ (6 * 6 - 3 * 6 + 2 = 20) ∧
    (8 + 8 + 8 = 24) := by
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
