-- Prove2me | solution 3 for CommutatorMagic.d6_unitary_orthogonal_kernels_three_real_roots
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:45:00.039879+00:00
-- url     : https://prove2.me/submissions/957e99c3-bc90-4603-83b5-fd86646c3edb

import Mathlib
import Definitions.hex_cc.hex_06.Def_CommutatorMagic_9R4V2A

open CommutatorMagic
theorem solution :
    let qU : Int → Int := fun u => 7 * u * u * u - 540 * u * u + 750 * u - 32
    let qO : Int → Int := fun u => 28 * u * u * u - 1890 * u * u + 2250 * u - 80
    (qU 0 < 0 ∧ qU 1 > 0 ∧ qU 2 < 0 ∧ qU 100 > 0) ∧
    (qO 0 < 0 ∧ qO 1 > 0 ∧ qO 2 < 0 ∧ qO 100 > 0) := by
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
