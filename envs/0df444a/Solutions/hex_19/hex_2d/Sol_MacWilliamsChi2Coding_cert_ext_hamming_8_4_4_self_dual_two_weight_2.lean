-- Prove2me | solution 2 for MacWilliamsChi2Coding.cert_ext_hamming_8_4_4_self_dual_two_weight
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:18:26.962516+00:00
-- url     : https://prove2.me/submissions/914450ba-8eab-46d5-a6b7-959c229440d2

import Mathlib
import Definitions.hex_38.hex_0c.Def_MacWilliamsChi2CodingCore_9Y783W

open MacWilliamsChi2Coding MacWilliamsChi2Coding.Q
theorem solution :
    checkDualOrthogonal 2 G_extHamming84 G_extHamming84 = true ∧
    weightEnumFromGen 2 8 G_extHamming84 = [1, 0, 0, 0, 14, 0, 0, 0, 1] ∧
    checkMacWilliams 8 4 2 [1, 0, 0, 0, 14, 0, 0, 0, 1] [1, 0, 0, 0, 14, 0, 0, 0, 1] = true ∧
    checkPlessMoments 8 4 2 [1, 0, 0, 0, 14, 0, 0, 0, 1] [1, 0, 0, 0, 14, 0, 0, 0, 1] = true ∧
    checkChi2Parseval 8 4 2 [1, 0, 0, 0, 14, 0, 0, 0, 1] [1, 0, 0, 0, 14, 0, 0, 0, 1] = true ∧
    bdDefect 4 8 [(4, 14), (8, 1)] = 0 := by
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
