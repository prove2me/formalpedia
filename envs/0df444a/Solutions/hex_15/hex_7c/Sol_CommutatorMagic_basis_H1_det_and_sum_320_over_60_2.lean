-- Prove2me | solution 2 for CommutatorMagic.basis_H1_det_and_sum_320_over_60
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:31.074089+00:00
-- url     : https://prove2.me/submissions/690d7233-bc8c-45c5-a0b0-293ea3b64a77

import Mathlib
import Definitions.hex_cc.hex_06.Def_CommutatorMagic_9R4V2A

open CommutatorMagic
theorem solution :
    (3 : Int) * (1 - 2) = -3 ∧
    (3 : Int) + 6 + 12 + 3 + 6 + 4 + 6 + 20 = 60 ∧
    (0 : Int) + 6 * 4 + 12 * 1 + 3 * 16 + 6 * 4 + 4 * 8 + 6 * 0 + 20 * 9 = 320 ∧
    (15 : Int) * 320 * 4 - 64 * 60 * 4 = 64 * 60 := by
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
