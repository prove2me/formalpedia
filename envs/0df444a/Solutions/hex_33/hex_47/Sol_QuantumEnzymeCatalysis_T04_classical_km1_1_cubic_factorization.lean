-- Prove2me | solution 1 for QuantumEnzymeCatalysis.T04_classical_km1_1_cubic_factorization
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T10:56:28.362293+00:00
-- url     : https://prove2.me/submissions/a9da1658-763e-438c-bf46-91269baf2945

import Mathlib.Tactic
theorem solution (s : Int) :
    s * (s * s) - 3 * s - 2 = (s - 2) * ((s + 1) * (s + 1)) := by ring
