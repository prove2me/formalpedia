-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.tailShiftMemV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T06:23:18.755008+00:00
-- url     : https://prove2.me/submissions/a3ee23b4-4566-48f9-814f-c20ae0e6f72e

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
set_option autoImplicit false
open scoped NNReal
open Kyprianou.Ch06
theorem solution (s : NNReal) (a : NNReal × Kyprianou.Ch06.ExcursionMarkV2) (h : s < a.1) : s ≤ a.1 := by
  exact le_of_lt h
