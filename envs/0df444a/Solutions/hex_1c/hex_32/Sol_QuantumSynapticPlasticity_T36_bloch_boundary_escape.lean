-- Prove2me | solution 1 for QuantumSynapticPlasticity.T36_bloch_boundary_escape
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T00:06:44.757766+00:00
-- url     : https://prove2.me/submissions/a876faea-7f12-4f49-a1ed-4268e24bbe62

import Mathlib.Tactic

theorem solution (w : Int) (hw : w ≠ 0) :
    0 < (-(w * 1)) * (-(w * 1)) ∧ 0 < (-(w * (-1))) * (-(w * (-1))) := by
  constructor <;> nlinarith [mul_self_pos.2 hw]
