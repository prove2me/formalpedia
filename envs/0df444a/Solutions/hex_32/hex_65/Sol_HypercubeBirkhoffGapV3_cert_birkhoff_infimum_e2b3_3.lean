-- Prove2me | solution 3 for HypercubeBirkhoffGapV3.cert_birkhoff_infimum_e2b3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:43:36.21865+00:00
-- url     : https://prove2.me/submissions/1666608c-0534-4910-8999-f8d0ede4a66a

import Mathlib
import Definitions.hex_45.hex_ce.Def_HypercubeBirkhoffGapV3_9XX9JZ

open HypercubeBirkhoffGapV3
theorem solution :
    qLt ⟨1, 41, by decide⟩ ⟨1, 14, by decide⟩ ∧
    qLt ⟨1, 14, by decide⟩ ⟨1, 5, by decide⟩ ∧
    qLt ⟨1, 5, by decide⟩ ⟨1, 2, by decide⟩ := by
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
