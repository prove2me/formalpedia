-- Prove2me | solution 1 for QuantumImmunology.T36_mimicry_supercritical_upper_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T04:26:08.357979+00:00
-- url     : https://prove2.me/submissions/d3507d57-c9e5-4462-82e1-7bfe1605a205

import Mathlib.Tactic

theorem solution (r S : Int) (hr : 0 < r) (hlt : r < S) :
    0 < S * S - r * r := by nlinarith
