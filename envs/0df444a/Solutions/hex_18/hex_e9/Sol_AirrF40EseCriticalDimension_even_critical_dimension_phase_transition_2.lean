-- Prove2me | solution 2 for AirrF40EseCriticalDimension.even_critical_dimension_phase_transition
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:41:53.086794+00:00
-- url     : https://prove2.me/submissions/03382d8d-fdbe-44c4-8127-bed1bb5479b2

import Mathlib
import Definitions.hex_e0.hex_cf.Def_EseCriticalDimensionCore_82B8AG

open AirrF40EseCriticalDimension
theorem solution (m : Nat) (hm : m ≥ 2) :
    (2 * (m - 1) > m + 1 ↔ m ≥ 4) ∧ (2 * (m - 1) = m + 1 ↔ m = 3) := by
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
