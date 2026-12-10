-- Prove2me | solution 2 for QuantumMolecularMotors.T16_drive_amgm_exact_deficit
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:16:36.805374+00:00
-- url     : https://prove2.me/submissions/8cf418eb-1968-4442-a429-f84bf5c9d2d3

import Theorems.hex_29.hex_c9.Thm_QuantumMolecularMotors_mul_add_sq
import Theorems.hex_27.hex_80.Thm_QuantumMolecularMotors_mul_sub_sq

open QuantumMolecularMotors

theorem solution (A d y : Int) :
    (A * A + A * y + d * d) * (A * A + A * y + d * d) - 4 * (A * y) * (A * A + d * d)
      = ((A * A + d * d) - A * y) * ((A * A + d * d) - A * y) := by
  have hrew : A * A + A * y + d * d = (A * A + d * d) + A * y := by omega
  rw [hrew, mul_add_sq (A * A + d * d) (A * y), mul_sub_sq (A * A + d * d) (A * y)]
  have h1 : 2 * (A * A + d * d) * (A * y) = 2 * ((A * y) * (A * A + d * d)) := by
    rw [Int.mul_assoc, Int.mul_comm (A * A + d * d) (A * y)]
  have h2 : 4 * (A * y) * (A * A + d * d) = 4 * ((A * y) * (A * A + d * d)) :=
    Int.mul_assoc 4 (A * y) (A * A + d * d)
  omega
