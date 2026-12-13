-- Prove2me | solution 2 for StabilizerChromaticChasm.grm332_spectral_moments
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:11.466433+00:00
-- url     : https://prove2.me/submissions/962c8523-ae17-4bf0-970e-ec84d32c88e7

import Mathlib
import Definitions.hex_a5.hex_3a.Def_StabilizerChromaticChasm_9W7RZK

open StabilizerChromaticChasm
theorem solution :
    (1 + 924 + 560 + 630 + 72 : Int) = 2187 ∧
    (1 * 560 + 924 * 20 + 560 * (-7) + 630 * (-16) + 72 * (-70) : Int) = 0 ∧
    (1 * 560 * 560 + 924 * 20 * 20 + 560 * (-7) * (-7) + 630 * (-16) * (-16) + 72 * (-70) * (-70) : Int)
      = 2187 * 560 ∧
    (1 + 560 / 70 : Nat) = 9 ∧ 70 * 8 = 560 := by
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
