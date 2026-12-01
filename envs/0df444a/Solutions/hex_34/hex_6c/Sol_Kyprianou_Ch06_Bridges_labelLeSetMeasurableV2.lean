-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.labelLeSetMeasurableV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T00:58:39.681686+00:00
-- url     : https://prove2.me/submissions/5aa65630-0803-4f9d-b4d9-554ef015cd4b

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    (s : NNReal) :
    MeasurableSet ({a : NNReal × ExcursionMarkV2 | a.1 ≤ s} : Set (NNReal × ExcursionMarkV2)) := by
  have hIic : MeasurableSet (Set.Iic s) :=
    measurableSet_Iic
  have hPre : MeasurableSet ((fun a : NNReal × ExcursionMarkV2 => a.1) ⁻¹' (Set.Iic s)) :=
    measurable_fst hIic
  have hEq : ({a : NNReal × ExcursionMarkV2 | a.1 ≤ s} : Set (NNReal × ExcursionMarkV2)) =
      ((fun a : NNReal × ExcursionMarkV2 => a.1) ⁻¹' (Set.Iic s)) := by
    rfl
  rw [hEq]
  exact hPre
