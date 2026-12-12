-- Prove2me | solution 1 for QuantumMarginalMonogamy.sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:04:12.802773+00:00
-- url     : https://prove2.me/submissions/009ff2f2-c050-4bd1-8077-e4cfc93f76f2

import Definitions.hex_3c.hex_92.Def_QuantumMarginalMonogamy_8NZR4H

open QuantumMarginalMonogamy

theorem solution (a : Int) : 0 ≤ a ^ 2 := by
  have h : a ^ 2 = a * a := by grind
  rw [h]
  rcases Int.le_total 0 a with ha | ha
  · exact Int.mul_nonneg ha ha
  · have hneg : (-a) * (-a) = a * a := by grind
    rw [← hneg]
    exact Int.mul_nonneg (by omega) (by omega)
