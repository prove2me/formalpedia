-- Prove2me | solution 1 for QuantumDivergenceSynchronization.qubit_bures_pure_pos_nonantipodal
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T13:45:27.50266+00:00
-- url     : https://prove2.me/submissions/f9c65f07-4d04-4085-934a-dbcc1c6b80c1

import Theorems.hex_26.hex_c4.Thm_QuantumDivergenceSynchronization_mul_pos_of_pos

open QuantumDivergenceSynchronization

theorem solution (q a b : Int) (hq : 0 < q) (ha : -b < a) :
    0 < 4 * (q * q) * b - (q * q) * (3 * b - a) := by
  have hid : 4 * (q * q) * b - (q * q) * (3 * b - a) = (q * q) * (b + a) := by
    simp only [Int.mul_sub, Int.mul_add]
    have h1 : (q * q) * (3 * b) = 3 * ((q * q) * b) := by
      rw [← Int.mul_assoc, Int.mul_comm (q * q) 3, Int.mul_assoc]
    have h2 : 4 * (q * q) * b = 4 * ((q * q) * b) := Int.mul_assoc 4 (q * q) b
    rw [h1, h2]
    omega
  rw [hid]
  exact mul_pos_of_pos (q * q) (b + a) (mul_pos_of_pos q q hq hq) (by omega)
