-- Prove2me | solution 2 for DephasingAugmentedBsm.thm15_kn_hierarchical_bracket_3_4
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:10.188983+00:00
-- url     : https://prove2.me/submissions/1f1521d1-b0f1-4a06-b3df-2731f6afae33

import Mathlib
import Definitions.hex_d2.hex_1d.Def_DephasingAugmentedAsymmetricBsm_8GM9P2

open DephasingAugmentedBsm DephasingAugmentedBsm.Mat2
theorem solution :
    let H (P G D : Int) := G ^ 2 * P * (2 * P + D) + 2 * G * (D - P) * (2 * P + D) * D
                         + (D - P) * (D - 2 * P) * D ^ 2
    H 750 88 1000 < 0 ∧ 0 < H 750 89 1000 := by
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
