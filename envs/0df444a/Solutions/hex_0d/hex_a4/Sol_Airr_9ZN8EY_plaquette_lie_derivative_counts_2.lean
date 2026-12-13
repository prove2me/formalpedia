-- Prove2me | solution 2 for Airr_9ZN8EY.plaquette_lie_derivative_counts
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:58.97831+00:00
-- url     : https://prove2.me/submissions/6831511f-459d-4620-8cab-a0551c4b7ad0

import Mathlib
theorem solution :
    -- L=3 (D4): C(2,2)=1, C(3,2)=3, 1^2+2^2=5
    -- L=4 (Z4): C(3,2)=3, C(4,2)=6, 1^2+2^2+3^2=14
    -- L=6 (hex): C(5,2)=10, C(6,2)=15, sum_{r=1}^5 r^2 = 55
    -- L=8 (2x2): C(7,2)=21, C(8,2)=28, sum_{r=1}^7 r^2 = 140
    (2 * 1 / 2 = 1) ∧ (3 * 2 / 2 = 3) ∧ (3 * 2 * 5 / 6 = 5) ∧
    (3 * 2 / 2 = 3) ∧ (4 * 3 / 2 = 6) ∧ (4 * 3 * 7 / 6 = 14) ∧
    (5 * 4 / 2 = 10) ∧ (6 * 5 * 11 / 6 = 55) ∧ (8 * 7 * 15 / 6 = 140) := by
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
