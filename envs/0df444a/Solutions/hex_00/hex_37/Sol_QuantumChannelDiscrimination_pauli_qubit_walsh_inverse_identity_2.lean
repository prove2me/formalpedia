-- Prove2me | solution 2 for QuantumChannelDiscrimination.pauli_qubit_walsh_inverse_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:44:59.581484+00:00
-- url     : https://prove2.me/submissions/04585eda-2e20-4454-94d1-269db53642df

import Mathlib
import Definitions.hex_23.hex_4e.Def_QuantumChannelDiscrimination_8VJRWE

open QuantumChannelDiscrimination
theorem solution (d0 dx dy dz : Int) (hsum : d0 + dx + dy + dz = 0) :
    let lx := d0 + dx - dy - dz
    let ly := d0 - dx + dy - dz
    let lz := d0 - dx - dy + dz
    lx + ly + lz = 4 * d0 ∧
    lx - ly - lz = 4 * dx ∧
    -lx + ly - lz = 4 * dy ∧
    -lx - ly + lz = 4 * dz := by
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
