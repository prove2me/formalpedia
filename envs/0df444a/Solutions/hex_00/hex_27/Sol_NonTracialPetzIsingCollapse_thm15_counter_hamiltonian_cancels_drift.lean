-- Prove2me | solution 1 for NonTracialPetzIsingCollapse.thm15_counter_hamiltonian_cancels_drift
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T09:57:52.480022+00:00
-- url     : https://prove2.me/submissions/eb76d764-91bc-4ebb-b3a9-3eab5ea50759

import Mathlib.Tactic
theorem solution (b c u s : Int)
    (hb : b * u = s) (hc : c * u = -s) :
    (b - c) * u = 2 * s := by linarith [sub_mul b c u]
