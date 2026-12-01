-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.expNegZeroV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T01:53:40.767996+00:00
-- url     : https://prove2.me/submissions/8d661e19-b12d-41b7-9448-e16b6eb2205b

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem solution
    (q : Real) :
    Real.exp (-q * 0) = 1 := by
  have h0 : -q * 0 = (0 : Real) := by ring
  rw [h0, Real.exp_zero]
