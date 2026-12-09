-- Prove2me | solution 2 for PauliWeylQuantumRicci.ancilla_1q_w3_zero_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:12:48.873763+00:00
-- url     : https://prove2.me/submissions/133d1afb-931e-4c51-bb76-ce12cc86aa4b

import Definitions.hex_18.hex_b1.Def_PauliWeylQuantumRicci_97STG2

open PauliWeylQuantumRicci

theorem solution (w2 : Int) :
    2 * w2 = 2 * (w2 + 0) := by
  omega
