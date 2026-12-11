-- Prove2me | solution 1 for QuantumEcology.T30_d3_witness_gershgorin_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T11:20:00.68439+00:00
-- url     : https://prove2.me/submissions/27d33ffa-47a0-4287-b89c-ebf3e40e0f88

import Mathlib.Tactic

theorem solution :
    (7 - 3 > 0) ∧ (2 * 2 * 2 < 3 * 3) := by decide
