-- Prove2me | solution 1 for CommutatorEuler.euler_multiplier_strict_bounds
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:13:12.049129+00:00
-- url     : https://prove2.me/submissions/e14ab8e5-dfba-499a-b3f3-7982c11a16eb

import Definitions.hex_a6.hex_4b.Def_CommutatorEuler_824AEH

open CommutatorEuler

theorem solution (d j : Nat) (hj : 1 ≤ j) (h : 2 * j ≤ d) :
    0 < d + 2 - j ∧ d + 2 - j < d + 2 := by
  constructor
  · omega
  · omega
