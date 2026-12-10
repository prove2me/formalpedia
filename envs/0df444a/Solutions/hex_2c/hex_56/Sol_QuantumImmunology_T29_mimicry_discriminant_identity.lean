-- Prove2me | solution 1 for QuantumImmunology.T29_mimicry_discriminant_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T04:24:16.427923+00:00
-- url     : https://prove2.me/submissions/e4db661a-3bc8-4eb5-bdaf-ea05512408e3

import Mathlib.Tactic

theorem solution (r x S : Int) :
    (S - r) * (S - r) + 4 * (r * (S - x)) = (S + r) * (S + r) - 4 * (r * x) := by ring
