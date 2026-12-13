-- Prove2me | solution 2 for JohnsonHalvedCubeSNFCore.t12_tri_lap_exponent_check
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:43:43.963214+00:00
-- url     : https://prove2.me/submissions/0e3fc4f8-075e-4f71-ad6c-55ffbd810acf

import Mathlib
import Definitions.hex_0c.hex_b4.Def_JohnsonHalvedCubeSNFCore_88FBDX

open JohnsonHalvedCubeSNFCore
theorem solution :
    4 + 1 + 1 + 3 + 1 = 10 ∧
    4 + 2 + 4 + 4 + 1 = 15 ∧
    6 + 1 + 8 + 5 + 1 = 21 ∧
    6 + 2 + 13 + 6 + 1 = 28 ∧
    8 + 1 + 19 + 7 + 1 = 36 := by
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
