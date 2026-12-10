-- Prove2me | solution 1 for QuantumImmunology.T27_mimicry_commutator_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T04:30:11.410679+00:00
-- url     : https://prove2.me/submissions/4df519d3-939d-402d-9e18-b213a60e9446

import Mathlib.Tactic
theorem solution (x S : Int) (hlo : 0 < x) (hhi : x < S) :
    0 < 2 * (x * (S - x)) := by
  have : 0 < S - x := by omega
  positivity
