-- Prove2me | solution 2 for MechanismStoppingDualityCore.qMul_zero_right
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:06:20.063912+00:00
-- url     : https://prove2.me/submissions/942303bd-0a4d-49c4-9e81-15199046d2c1

import Definitions.hex_1b.hex_49.Def_MechanismStoppingDualityCore_86GAEM

open MechanismStoppingDualityCore

theorem solution (a : RatQ) : qEq (qMul a qZero) qZero := by
  simp only [qEq, qMul, qZero, Int.natCast_mul]; grind
