-- Prove2me | solution 2 for QuantumGraphPowerInertia.thm3_transitive_cotangent_count_and_half_ratio
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:42:42.055596+00:00
-- url     : https://prove2.me/submissions/a853d48b-476e-4b74-a03f-aed2a92d0a9b

import Mathlib
import Definitions.hex_fa.hex_5c.Def_QuantumGraphPowerInertiaCore_954B6R

open QuantumGraphPowerInertia
theorem solution (r : Int) (hr : r ≥ 3) :
    (2 * ((r + 3) / 4) < r + 1) ∧
    (2 * ((3 + 3) / 4) = 2 ∧ 2 * ((4 + 3) / 4) = 2) := by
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
