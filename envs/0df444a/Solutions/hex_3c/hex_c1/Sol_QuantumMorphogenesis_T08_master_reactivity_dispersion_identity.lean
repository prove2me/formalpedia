-- Prove2me | solution 1 for QuantumMorphogenesis.T08_master_reactivity_dispersion_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T08:14:48.432591+00:00
-- url     : https://prove2.me/submissions/ff32248d-4ae4-4b96-96e8-678b5cb1a6a9

import Mathlib

theorem solution (g1 g2 a b : Int) :
    (b - a) * (b - a) - 4 * (g1 * g2 - a * b) = (a + b) * (a + b) - 4 * (g1 * g2) := by ring
