-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.survivalLtTopV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T01:49:41.612139+00:00
-- url     : https://prove2.me/submissions/94743d13-be36-43ff-8f4a-c5d16bcd1dcd

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem solution
    (q s : Real) :
    ENNReal.ofReal (Real.exp (-q * s)) < ⊤ := by
  exact ENNReal.ofReal_lt_top
