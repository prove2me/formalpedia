-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.expNegZeroV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:04:51.234467+00:00
-- url     : https://prove2.me/submissions/37d3d2ea-65db-4aba-8531-29dabad908c6

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06
theorem solution
    (q : Real) :
    Real.exp (-q * 0) = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
