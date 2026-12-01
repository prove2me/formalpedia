-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.survivalOfRealExpFiniteV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T01:24:37.250966+00:00
-- url     : https://prove2.me/submissions/172f8169-e019-434e-85bd-729af75e5346

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06

theorem solution
    (q t : Real) :
    ENNReal.ofReal (Real.exp (-q * t)) < ⊤ := by
  exact ENNReal.ofReal_lt_top
