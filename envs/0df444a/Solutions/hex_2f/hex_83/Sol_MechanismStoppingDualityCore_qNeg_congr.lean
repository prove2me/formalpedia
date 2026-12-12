-- Prove2me | solution 1 for MechanismStoppingDualityCore.qNeg_congr
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:07:28.00438+00:00
-- url     : https://prove2.me/submissions/686e2aa4-c55c-4a92-85d0-fbe5387b9cdd

import Definitions.hex_1b.hex_49.Def_MechanismStoppingDualityCore_86GAEM

open MechanismStoppingDualityCore

theorem solution {a a' : RatQ} (ha : qEq a a') : qEq (qNeg a) (qNeg a') := by
  simp only [qEq, qNeg] at ha ⊢; grind
