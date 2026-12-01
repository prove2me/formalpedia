-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.survivalPosV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T01:49:31.642519+00:00
-- url     : https://prove2.me/submissions/dcea724a-286a-4c8f-a887-5306d3190c6d

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem solution
    (q s : Real) :
    ENNReal.ofReal (Real.exp (-q * s)) ≠ 0 := by
  have hpos : (0 : ENNReal) < ENNReal.ofReal (Real.exp (-q * s)) :=
    ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  exact ne_of_gt hpos
