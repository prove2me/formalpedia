-- Prove2me | solution 3 for WignerMomentMagic.T18_strange_state_saturation_and_strict_B4_gt_B6
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:50.66017+00:00
-- url     : https://prove2.me/submissions/773f4cdc-4732-450f-bd7a-684fc276f65f

import Mathlib
import Definitions.hex_88.hex_46.Def_WignerMomentMagicCert_8DTR6V

open WignerMomentMagic
theorem solution :
    sumRaw strange_d3 = 18 ∧
    sumNeg strange_d3 = 6 ∧
    sumPow 3 strange_d3 = 0 ∧
    sumXPolySq [-3, 1] strange_d3 + 81 * sumNeg strange_d3 = 0 ∧
    sumPow 4 strange_d3 * sumPow 4 strange_d3 < sumPow 2 strange_d3 * sumPow 6 strange_d3 := by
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
