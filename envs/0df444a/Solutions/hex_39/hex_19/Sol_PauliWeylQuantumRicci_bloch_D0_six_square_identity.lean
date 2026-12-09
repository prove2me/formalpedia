-- Prove2me | solution 1 for PauliWeylQuantumRicci.bloch_D0_six_square_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T18:22:44.420861+00:00
-- url     : https://prove2.me/submissions/6acdbf4c-7c6e-4b2b-8b0f-08027a3552b9

import Definitions.hex_18.hex_b1.Def_PauliWeylQuantumRicci_97STG2

open PauliWeylQuantumRicci

theorem solution (d1 d2 w3 r1 r2 r3 v1 v2 v3 : Int) :
    blochQ0Twice d1 d2 w3 r1 r2 r3 v1 v2 v3 =
    blochSOSTwice d1 d2 w3 r1 r2 r3 v1 v2 v3 := by
  unfold blochQ0Twice blochSOSTwice blochC1 blochC2 blochC3
  grind
