-- Prove2me | solution 1 for NonCommutativeEvolutionaryDynamics.quantum_fisher_identity_bloch
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:44:17.103831+00:00
-- url     : https://prove2.me/submissions/61b75558-a3da-4024-a108-b9c9cd7bbc52

import Definitions.hex_d8.hex_b1.Def_NonCommutativeEvolutionaryDynamics_9MQ8ES

open NonCommutativeEvolutionaryDynamics

theorem solution (s Om y z : Int) :
    s * (s * (1 - z * z) + 2 * Om * y) = blochVarF4 s z + blochCommHF2 s Om y := by
  dsimp [blochVarF4, blochCommHF2]
  rw [Int.mul_add]
  have h1 : s * (s * (1 - z * z)) = s * s * (1 - z * z) := by rw [Int.mul_assoc]
  have h2 : s * (2 * Om * y) = 2 * s * Om * y := by
    simp only [Int.mul_assoc, Int.mul_left_comm]
  rw [h1, h2]
