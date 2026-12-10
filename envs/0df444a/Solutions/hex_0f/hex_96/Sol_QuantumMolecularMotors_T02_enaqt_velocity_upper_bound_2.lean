-- Prove2me | solution 2 for QuantumMolecularMotors.T02_enaqt_velocity_upper_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:13:16.690372+00:00
-- url     : https://prove2.me/submissions/40e83ccd-4df0-4508-ac75-bf187576027c

import Theorems.hex_c9.hex_70.Thm_QuantumMolecularMotors_T01_enaqt_amgm_exact_deficit
import Theorems.hex_9f.hex_2a.Thm_QuantumMolecularMotors_sq_nonneg

open QuantumMolecularMotors

theorem solution (A d y : Int) (_hA : 0 < A) (_hd : 0 < d) :
    A * (2 * d + y) ≤ A * A + A * y + d * d := by
  have h1 : A * (2 * d + y) = 2 * A * d + A * y := by
    rw [Int.mul_add]
    have : A * (2 * d) = 2 * A * d := by
      rw [Int.mul_left_comm A 2 d, ← Int.mul_assoc]
    omega
  have hsq : 0 ≤ (A - d) * (A - d) := sq_nonneg (A - d)
  have hd2 := T01_enaqt_amgm_exact_deficit A d
  omega
