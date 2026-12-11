-- Prove2me | solution 1 for QuantumSynapticPlasticity.T30_singular_limit_purity_bounds
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T00:08:30.546837+00:00
-- url     : https://prove2.me/submissions/e0c2585e-ce29-4729-9481-21d340408a43

import Mathlib.Tactic

theorem solution (a w : Int) (ha : 0 < a) (hpt : a < 2 * w) :
    4 * (w * w) < 4 * (w * w) + a * a ∧ 4 * (w * w) + a * a < 8 * (w * w) := by
  constructor
  · nlinarith
  · nlinarith [mul_pos (sub_pos.2 hpt) (show (0:Int) < 2*w+a by linarith)]
