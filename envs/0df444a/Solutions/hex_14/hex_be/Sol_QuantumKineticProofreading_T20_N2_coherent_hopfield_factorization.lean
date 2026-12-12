-- Prove2me | solution 1 for QuantumKineticProofreading.T20_N2_coherent_hopfield_factorization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:40:40.054874+00:00
-- url     : https://prove2.me/submissions/4b521cf6-db63-4333-a1ca-ab1c65d3c6b6

import Definitions.hex_0e.hex_4a.Def_QuantumKineticProofreading_9X98SA

open QuantumKineticProofreading

theorem solution (p q Om g : Int) :
    (q * q) * (2 * (Om * Om) * (p * p) + (q * q) * (g * g)) *
      (8 * (Om * Om) * (p * p) + (q * q) * (g * g)) -
    (p * p) * (q * q) * (2 * (Om * Om) + g * g) * (8 * (Om * Om) + g * g) * (q * q) =
    (q * q) * ((q - p) * (q + p)) * (q * (g * g) - 4 * (Om * Om) * p) * (q * (g * g) + 4 * (Om * Om) * p) := by
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
             Int.mul_assoc, Int.mul_left_comm, Int.mul_comm, Int.reduceMul]
  omega
