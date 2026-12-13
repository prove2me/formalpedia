-- Prove2me | solution 2 for YM182.joint_sign_partner_absorption_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:15:15.449371+00:00
-- url     : https://prove2.me/submissions/fa8ac83a-8784-4c72-8acd-0297ca92666b

import Mathlib
theorem solution (a q : Nat) (h : 24 * q < 2 * a) :
    0 < 2 * a - 24 * q ∧ (2 * a - 24 * q) + 24 * q = 2 * a ∧ 2 * a - 24 * q ≤ 2 * a + 8 * q := by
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
