-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.survivalSetMeasurableV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T00:36:02.612338+00:00
-- url     : https://prove2.me/submissions/bcedf07e-f976-4998-b849-87547c24f3ad

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (life : Omega → WithTop NNReal) (hLife : Measurable life)
    (s : NNReal) :
    MeasurableSet {w : Omega | (s : WithTop NNReal) < life w} := by
  have heq : {w : Omega | (s : WithTop NNReal) < life w} = life ⁻¹' Set.Ioi (s : WithTop NNReal) := rfl
  rw [heq]
  exact hLife measurableSet_Ioi
