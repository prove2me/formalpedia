-- Prove2me | solution 2 for NonTracialAsymmetricBsm.thm18_wf4_asymptotic_threshold_9_13
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:43:46.009689+00:00
-- url     : https://prove2.me/submissions/a494b208-c681-405e-bb64-990b36cc9657

import Mathlib
import Definitions.hex_c9.hex_f9.Def_NonTracialAsymmetricQuantumBsm_9DF9PZ

open NonTracialAsymmetricBsm NonTracialAsymmetricBsm.Mat2
theorem solution (u D : Int) :
    (52 * (u * u) - 36 * (D * D) = 4 * (13 * (u * u) - 9 * (D * D))) ∧
    (0 < 52 * (u * u) - 36 * (D * D) ↔ 9 * (D * D) < 13 * (u * u)) := by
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
