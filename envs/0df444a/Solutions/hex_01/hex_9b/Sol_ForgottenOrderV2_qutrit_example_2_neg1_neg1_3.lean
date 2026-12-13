-- Prove2me | solution 3 for ForgottenOrderV2.qutrit_example_2_neg1_neg1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:42:32.645869+00:00
-- url     : https://prove2.me/submissions/26013607-1538-4501-84a0-375ba6c9c225

import Mathlib
import Definitions.hex_fe.hex_76.Def_ForgottenOrderV2_9T4RBD

open ForgottenOrderV2
theorem solution :
    imax (2 - (-1)) ((-1) - (-1)) = 3 ∧
    6 * ((iabs 2 + iabs (-1) + iabs (-1)) + 2 * iabs (-1)) = 36 := by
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
