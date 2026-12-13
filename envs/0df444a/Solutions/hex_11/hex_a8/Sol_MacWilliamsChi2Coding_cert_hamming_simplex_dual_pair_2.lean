-- Prove2me | solution 2 for MacWilliamsChi2Coding.cert_hamming_simplex_dual_pair
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:18:27.008809+00:00
-- url     : https://prove2.me/submissions/ef46b903-cbcb-440a-9723-75381185dd76

import Mathlib
import Definitions.hex_38.hex_0c.Def_MacWilliamsChi2CodingCore_9Y783W

open MacWilliamsChi2Coding MacWilliamsChi2Coding.Q
theorem solution :
    checkDualOrthogonal 2 G_hamming74 G_simplex73 = true ∧
    weightEnumFromGen 2 7 G_hamming74 = [1, 0, 0, 7, 7, 0, 0, 1] ∧
    weightEnumFromGen 2 7 G_simplex73 = [1, 0, 0, 0, 7, 0, 0, 0] ∧
    checkMacWilliams 7 4 2 [1, 0, 0, 7, 7, 0, 0, 1] [1, 0, 0, 0, 7, 0, 0, 0] = true ∧
    checkPlessMoments 7 4 2 [1, 0, 0, 7, 7, 0, 0, 1] [1, 0, 0, 0, 7, 0, 0, 0] = true ∧
    checkChi2Parseval 7 4 2 [1, 0, 0, 7, 7, 0, 0, 1] [1, 0, 0, 0, 7, 0, 0, 0] = true := by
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
