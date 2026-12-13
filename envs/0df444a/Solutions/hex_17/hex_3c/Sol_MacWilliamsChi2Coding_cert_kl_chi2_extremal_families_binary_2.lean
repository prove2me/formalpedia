-- Prove2me | solution 2 for MacWilliamsChi2Coding.cert_kl_chi2_extremal_families_binary
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:18:27.150247+00:00
-- url     : https://prove2.me/submissions/50bba039-6c4c-45f5-9fc9-2b27c149e95d

import Mathlib
import Definitions.hex_38.hex_0c.Def_MacWilliamsChi2CodingCore_9Y783W

open MacWilliamsChi2Coding MacWilliamsChi2Coding.Q
theorem solution :
    checkDualOrthogonal 2 G_even65 G_rep61 = true ∧
    weightEnumFromGen 2 6 G_even65 = [1, 0, 15, 0, 15, 0, 1] ∧
    weightEnumFromGen 2 6 G_rep61 = [1, 0, 0, 0, 0, 0, 1] ∧
    checkMacWilliams 6 5 2 [1, 0, 15, 0, 15, 0, 1] [1, 0, 0, 0, 0, 0, 1] = true ∧
    checkChi2Parseval 6 5 2 [1, 0, 15, 0, 15, 0, 1] [1, 0, 0, 0, 0, 0, 1] = true ∧
    weightEnumFromGen 2 5 G_zero50 = [1, 0, 0, 0, 0, 0] ∧
    weightEnumFromGen 2 5 G_full55 = [1, 5, 10, 10, 5, 1] ∧
    checkMacWilliams 5 0 2 [1, 0, 0, 0, 0, 0] [1, 5, 10, 10, 5, 1] = true ∧
    checkPlessMoments 5 0 2 [1, 0, 0, 0, 0, 0] [1, 5, 10, 10, 5, 1] = true ∧
    checkChi2Parseval 5 0 2 [1, 0, 0, 0, 0, 0] [1, 5, 10, 10, 5, 1] = true := by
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
