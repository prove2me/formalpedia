-- Prove2me | solution 1 for QuantumKineticProofreading.T02_eq_no_free_fidelity_detuned
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:36:02.849455+00:00
-- url     : https://prove2.me/submissions/7a9f7555-abec-4324-8f2b-a908d61e23d9

import Definitions.hex_0e.hex_4a.Def_QuantumKineticProofreading_9X98SA

open QuantumKineticProofreading

theorem solution (f g TR TW : Int) :
    f * (2 * TW + g) * (2 * TR + g) = f * ((2 * TR + g) * (2 * TW + g)) := by
  rw [Int.mul_assoc, Int.mul_comm (2 * TW + g) (2 * TR + g)]
