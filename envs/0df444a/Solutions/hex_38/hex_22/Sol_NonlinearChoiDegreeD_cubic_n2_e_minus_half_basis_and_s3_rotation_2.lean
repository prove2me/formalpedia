-- Prove2me | solution 2 for NonlinearChoiDegreeD.cubic_n2_e_minus_half_basis_and_s3_rotation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:56.904667+00:00
-- url     : https://prove2.me/submissions/1f2b0496-9b4d-4cf6-a88f-8b4b73565524

import Mathlib
import Definitions.hex_64.hex_cb.Def_NonlinearChoiDegreeD_88JV9H

open NonlinearChoiDegreeD
theorem solution :
    (∀ i : Fin 16, mat16Vec cubicC3N2 eHalfV1 i = -3 * eHalfV1 i) ∧
    (∀ i : Fin 16, mat16Vec cubicC3N2 eHalfV2 i = -3 * eHalfV2 i) ∧
    vec16Dot eHalfV1 eHalfV1 = 4 ∧
    vec16Dot eHalfV2 eHalfV2 = 12 ∧
    vec16Dot eHalfV1 eHalfV2 = 0 ∧
    (∀ i : Fin 16, 2 * applyCyc16 eHalfV1 i = -eHalfV1 i - eHalfV2 i) ∧
    (∀ i : Fin 16, 2 * applyCyc16 eHalfV2 i = 3 * eHalfV1 i - eHalfV2 i) := by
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
