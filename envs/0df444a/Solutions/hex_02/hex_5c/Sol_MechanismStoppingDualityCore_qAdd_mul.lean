-- Prove2me | solution 1 for MechanismStoppingDualityCore.qAdd_mul
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:06:59.634866+00:00
-- url     : https://prove2.me/submissions/a4b38480-38aa-40b4-be66-68f168095b5d

import Definitions.hex_1b.hex_49.Def_MechanismStoppingDualityCore_86GAEM

open MechanismStoppingDualityCore

theorem solution (a b c : RatQ) : qEq (qMul (qAdd a b) c) (qAdd (qMul a c) (qMul b c)) := by
  simp only [qEq, qMul, qAdd, Int.natCast_mul]; grind
