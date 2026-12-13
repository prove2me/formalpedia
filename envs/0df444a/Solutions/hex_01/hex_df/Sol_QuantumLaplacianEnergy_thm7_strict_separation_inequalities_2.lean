-- Prove2me | solution 2 for QuantumLaplacianEnergy.thm7_strict_separation_inequalities
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:43:44.946255+00:00
-- url     : https://prove2.me/submissions/b36f5fbc-76ef-44cb-a544-e5f1fe7911e6

import Mathlib
import Definitions.hex_d5.hex_06.Def_QuantumLaplacianEnergyCore_8DDSZ5

open QuantumLaplacianEnergy QuantumLaplacianEnergy.ZGauss
theorem solution :
    (16 < 20) ∧
    (20 < 36) ∧
    (256 < 300) ∧
    (1444 < 1620) ∧
    (38 * 38 < 36 * 41) ∧
    (198 * 198 < 3600 * 11) ∧
    (236 ≤ 38 + 198) := by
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
