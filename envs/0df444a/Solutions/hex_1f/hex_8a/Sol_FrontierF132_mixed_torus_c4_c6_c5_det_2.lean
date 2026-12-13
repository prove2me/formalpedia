-- Prove2me | solution 2 for FrontierF132.mixed_torus_c4_c6_c5_det
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:15:03.586223+00:00
-- url     : https://prove2.me/submissions/90130c19-3dfc-404a-855d-82328d5fad1b

import Mathlib
theorem solution :
    let delta : Nat := 5 * (1 * 16 * 5) + 6 * 32
    delta = 592 ∧ (1 ^ 6 * 2 ^ 3 * 74 : Nat) = 592 := by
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
