-- Prove2me | solution 1 for QuantumMolecularMotors.T26_ps_window_strictly_below_four
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:19:16.751561+00:00
-- url     : https://prove2.me/submissions/64c998d7-e412-4a3d-aeeb-79d92929f7e5

import Theorems.hex_9e.hex_06.Thm_QuantumMolecularMotors_T25_load_nogo_sum_of_squares_identity

open QuantumMolecularMotors

theorem solution (A : Int) (hA : 0 ≤ A) :
    (A * A) * (6 - A) < 4 * (6 + A) := by
  have h := (T25_load_nogo_sum_of_squares_identity A hA)
  have h1 : 4 * (6 + A) - (A * A) * (6 - A) = A * A * A - 6 * (A * A) + 4 * A + 24 := by
    rw [Int.mul_add, Int.mul_sub]
    have c1 : (A * A) * 6 = 6 * (A * A) := Int.mul_comm (A * A) 6
    omega
  omega
