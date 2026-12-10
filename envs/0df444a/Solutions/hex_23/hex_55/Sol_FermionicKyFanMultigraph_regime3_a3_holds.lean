-- Prove2me | solution 1 for FermionicKyFanMultigraph.regime3_a3_holds
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T03:41:26.616276+00:00
-- url     : https://prove2.me/submissions/5a130788-08ab-4c31-a6f9-9ac408682688

import Mathlib.Tactic

theorem solution (r : Int) (hr : 2 ≤ r) :
    0 < 3 * (r + 1) * (3 * r + 1) - 2 * (r - 1) * (4 * r + 1) := by
  nlinarith
