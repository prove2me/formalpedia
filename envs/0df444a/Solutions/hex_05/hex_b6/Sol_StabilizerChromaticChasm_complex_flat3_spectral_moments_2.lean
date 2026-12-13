-- Prove2me | solution 2 for StabilizerChromaticChasm.complex_flat3_spectral_moments
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:57.854625+00:00
-- url     : https://prove2.me/submissions/eba162d4-31ca-4d2a-9b89-1cc57dcb5ff2

import Mathlib
import Definitions.hex_a5.hex_3a.Def_StabilizerChromaticChasm_9W7RZK

open StabilizerChromaticChasm
theorem solution :
    (1 + 21 + 7 + 7 + 168 + 168 + 56 + 28 + 56 : Int) = 512 ∧
    (1 * 161 + 21 * 25 + 7 * 17 + 7 * 9 + 168 * 5 + 168 * 1
      + 56 * (-3) + 28 * (-15) + 56 * (-23) : Int) = 0 ∧
    (1 * 161 * 161 + 21 * 25 * 25 + 7 * 17 * 17 + 7 * 9 * 9 + 168 * 5 * 5 + 168 * 1 * 1
      + 56 * (-3) * (-3) + 28 * (-15) * (-15) + 56 * (-23) * (-23) : Int) = 512 * 161 ∧
    (1 + 161 / 23 : Nat) = 8 ∧ 23 * 7 = 161 := by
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
