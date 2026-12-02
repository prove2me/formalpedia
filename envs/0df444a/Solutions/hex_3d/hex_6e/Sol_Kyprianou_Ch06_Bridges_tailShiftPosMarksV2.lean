-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.tailShiftPosMarksV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T10:00:41.347151+00:00
-- url     : https://prove2.me/submissions/293dd642-281f-4b08-9d56-481c6fc1c662

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (s : NNReal) (a : NNReal × ExcursionMarkV2) (h : s < a.1) :
    0 < a.1 - s := by
  exact tsub_pos_of_lt h
