-- Prove2me | solution 1 for QuantumChemotaxis.T14_envelope_turning_point
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T06:57:20.83095+00:00
-- url     : https://prove2.me/submissions/f9e053ed-b2e1-498b-b523-fe821741e35d

import Mathlib

theorem solution (rn rd : Int) :
    rd * rd + 2 * (2 * (rd * rd) + 4 * (rn * rn)) + 4 * (rd * rd - 5 * (rn * rn)) =
    3 * (3 * (rd * rd) - 4 * (rn * rn)) := by ring
