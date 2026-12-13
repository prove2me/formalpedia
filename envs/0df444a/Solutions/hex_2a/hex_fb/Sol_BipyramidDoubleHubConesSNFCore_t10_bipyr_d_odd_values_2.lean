-- Prove2me | solution 2 for BipyramidDoubleHubConesSNFCore.t10_bipyr_d_odd_values
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:43:05.077541+00:00
-- url     : https://prove2.me/submissions/90102efb-fb05-491b-bd34-3cd1828f71b8

import Mathlib
import Definitions.hex_b0.hex_84.Def_BipyramidDoubleHubConesSNFCore_9NQBNS

open BipyramidDoubleHubConesSNFCore
theorem solution :
    4 * (5 - 4) = 4 ∧ 4 * (7 - 4) = 12 ∧ 4 * (9 - 4) = 20 ∧
    4 * (11 - 4) = 28 ∧ 4 * (15 - 4) = 44 ∧ 4 * (17 - 4) = 52 := by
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
