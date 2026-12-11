-- Prove2me | solution 1 for QuantumEpigenetics.T17_maxwell_envelope_amgm_d3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T03:03:18.357194+00:00
-- url     : https://prove2.me/submissions/6496f629-b114-48d7-b50a-e886fa81552f

import Theorems.hex_51.hex_2a.Thm_QuantumEpigenetics_cube_amgm_d3_aux
import Theorems.hex_e7.hex_be.Thm_QuantumEpigenetics_sq_pos_of_ne_zero

open QuantumEpigenetics

theorem solution (p q S : Int) (hsum : p + 2 * q = 3 * S)
    (hq : 0 ≤ q) (hgt : q < p) :
    0 < (3 * S) * (3 * S) * (3 * S) - 27 * (p * (q * q)) := by
  have hS : 3 * S = 3 * q + (p - q) := by omega
  have hp : p * (q * q) = (q + (p - q)) * (q * q) := by
    have : p = q + (p - q) := by omega
    rw [← this]
  have h8 : 9 * q + (p - q) = p + 8 * q := by omega
  rw [hS, hp, cube_amgm_d3_aux q (p - q), h8]
  exact Int.mul_pos (sq_pos_of_ne_zero (p - q) (by omega)) (by omega)
