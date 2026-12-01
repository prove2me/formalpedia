-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.labelGtSetMeasurableV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T00:58:48.771387+00:00
-- url     : https://prove2.me/submissions/771665ba-3e50-49fb-90c9-08d8c8035fa7

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    (s : NNReal) :
    MeasurableSet ({a : NNReal × ExcursionMarkV2 | s < a.1} : Set (NNReal × ExcursionMarkV2)) := by
  have hIoi : MeasurableSet (Set.Ioi s) :=
    measurableSet_Ioi
  have hPre : MeasurableSet ((fun a : NNReal × ExcursionMarkV2 => a.1) ⁻¹' (Set.Ioi s)) :=
    measurable_fst hIoi
  have hEq : ({a : NNReal × ExcursionMarkV2 | s < a.1} : Set (NNReal × ExcursionMarkV2)) =
      ((fun a : NNReal × ExcursionMarkV2 => a.1) ⁻¹' (Set.Ioi s)) := by
    rfl
  rw [hEq]
  exact hPre
