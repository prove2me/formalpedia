-- Prove2me | solution 1 for MechanismStoppingDualityCore.qMul_zero_right
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T02:04:42.745366+00:00
-- url     : https://prove2.me/submissions/52462799-83d0-406d-b5c6-022a9b134d74

import Definitions.hex_1b.hex_49.Def_MechanismStoppingDualityCore_86GAEM

open MechanismStoppingDualityCore

theorem solution (a : RatQ) : qEq (qMul a qZero) qZero := by
  simp [qEq, qMul, qZero]
