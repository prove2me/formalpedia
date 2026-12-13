-- Prove2me | solution 2 for FiniteFreeAnticommutator.real_stability_failure_O2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:16:45.473506+00:00
-- url     : https://prove2.me/submissions/725d77d4-85de-4e4a-a330-412ee8a07984

import Mathlib
theorem solution :
    let im_w1 : Int := 29
    let im_w2 : Int := 5
    let im_x  : Int := 2
    im_w1 > 0 ∧ im_w2 > 0 ∧ im_x > 0 ∧
    8 * (-(im_x * im_x)) + 8 * (-(im_w1 + im_w2) * im_x) - (-(im_w1 - im_w2) * (im_w1 - im_w2)) = 0 := by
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
