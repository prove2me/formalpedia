-- Prove2me | solution 1 for QuantumMarginalMonogamy.three_qubit_regime_i_feasibility_iff_product_bloch
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:05:59.818585+00:00
-- url     : https://prove2.me/submissions/4b767c22-5274-4515-b761-2c8dc5ddf5f6

import Definitions.hex_3c.hex_92.Def_QuantumMarginalMonogamy_8NZR4H

open QuantumMarginalMonogamy

theorem solution (s rA rB rC : Int) :
    let qA := s ^ 2 - rA ^ 2
    let qB := s ^ 2 - rB ^ 2
    let qC := s ^ 2 - rC ^ 2
    s ^ 2 * (qB + qC - qA) - qB * qC = (s * rA) ^ 2 - (rB * rC) ^ 2 := by
  grind
