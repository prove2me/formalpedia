-- Prove2me | solution 1 for QuantumMarginalMonogamy.sq_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:04:24.248651+00:00
-- url     : https://prove2.me/submissions/2ab4bb68-a16f-4a7d-b7ce-91b6133634c6

import Definitions.hex_3c.hex_92.Def_QuantumMarginalMonogamy_8NZR4H

open QuantumMarginalMonogamy

theorem solution {a : Int} (ha : 0 < a) : 0 < a ^ 2 := by
  have h : a ^ 2 = a * a := by grind
  rw [h]
  exact Int.mul_pos ha ha
