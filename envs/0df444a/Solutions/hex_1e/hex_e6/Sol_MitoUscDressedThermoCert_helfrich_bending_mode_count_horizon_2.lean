-- Prove2me | solution 2 for MitoUscDressedThermoCert.helfrich_bending_mode_count_horizon
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:15:03.563735+00:00
-- url     : https://prove2.me/submissions/2d8c833f-b7cd-4eaa-ba6e-aaff64256295

import Mathlib
theorem solution (M : Nat) (hM : 54 <= M) :
    53 * 7456 < 400700 /\
    400700 < 54 * 7456 /\
    400700 < M * 7456 := by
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
