-- Prove2me | solution 2 for QuantumEpigenetics.T31_yamanaka_reset_speed_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:06:34.178151+00:00
-- url     : https://prove2.me/submissions/fde0642a-25c7-47b3-8dba-394e4d0df493

import Theorems.hex_1e.hex_6d.Thm_QuantumEpigenetics_sq_nonneg
import Theorems.hex_69.hex_03.Thm_QuantumEpigenetics_sq_sub_eq

open QuantumEpigenetics

theorem solution (p S : Int) :
    4 * (p * (S - p)) ≤ S * S := by
  have hsq := sq_nonneg (S - 2 * p)
  rw [sq_sub_eq] at hsq
  have h1 : 2 * p * (2 * p) = 4 * (p * p) := by
    rw [Int.mul_assoc 2 p (2 * p), ← Int.mul_assoc p 2 p, Int.mul_comm p 2,
        Int.mul_assoc 2 p p, ← Int.mul_assoc 2 2]; rfl
  have h2 : 2 * (S * (2 * p)) = 4 * (p * S) := by
    rw [Int.mul_comm S (2 * p), Int.mul_assoc 2 p S, ← Int.mul_assoc 2 2]; rfl
  rw [h1, h2] at hsq
  rw [Int.mul_sub]
  omega
