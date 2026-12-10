-- Prove2me | solution 1 for QuantumImmunology.T14_red_queen_strict_rotation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T04:37:01.5055+00:00
-- url     : https://prove2.me/submissions/7ef456cb-cf93-4b96-b383-02a7bef23cb2

import Mathlib.Tactic.Positivity
theorem solution (alpha L : Int) (ha : 0 < alpha) (hL : 0 < L) :
    0 < alpha * L := by positivity
