-- Prove2me | solution 1 for PauliWeylQuantumRicci.ancilla_1q_null_vector_11
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:11:36.519573+00:00
-- url     : https://prove2.me/submissions/ecebe1c8-831b-480f-aca4-deae3a3ece3c

import Definitions.hex_18.hex_b1.Def_PauliWeylQuantumRicci_97STG2

open PauliWeylQuantumRicci

theorem solution (w1 w2 w3 : Int) :
    ancillaD00 w1 w2 w3 + 2 * ancillaD01 w1 w2 w3 + ancillaD11 w1 w2 w3 = 0 := by
  unfold ancillaD00 ancillaD01 ancillaD11
  grind
