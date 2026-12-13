-- Prove2me | solution 2 for Airr_9ZN8EY.split_basepoint_and_commutator_amgm_bounds
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:58.513076+00:00
-- url     : https://prove2.me/submissions/dc710bba-3336-4ec2-b1f6-e4e4ddaad204

import Mathlib
theorem solution :
    -- L=3: c = (1,3,1), sum c^2 = 11, sum c = 5, max((3-2)*c + 5) = 8
    -- L=4: c = (1,3,3,1), sum c^2 = 20, sum c = 8, max((4-2)*c + 8) = 14
    -- L=6: c = (1,3,5,5,3,1), sum c^2 = 70
    (1 * 1 + 3 * 3 + 1 * 1 = 11) ∧ (1 + 3 + 1 = 5) ∧ (1 * 3 + 5 = 8) ∧
    (1 * 1 + 3 * 3 + 3 * 3 + 1 * 1 = 20) ∧ (1 + 3 + 3 + 1 = 8) ∧ (2 * 3 + 8 = 14) ∧
    (2 * (1 * 1 + 3 * 3 + 5 * 5) = 70) := by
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
