-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.priorRestrictMapMeasurableV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T00:14:16.687231+00:00
-- url     : https://prove2.me/submissions/0f5e8fa9-2bfe-4cea-97c1-a578adf7e5bd

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem solution
    (s : NNReal) :
    Measurable (fun mu : Measure (NNReal × ExcursionMarkV2) => mu.restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) := by
  apply Measure.measurable_of_measurable_coe
  intro T hT
  have hS : MeasurableSet {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} :=
    measurable_fst measurableSet_Iic
  have hEq : (fun mu : Measure (NNReal × ExcursionMarkV2) => (mu.restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) T)
      = (fun mu : Measure (NNReal × ExcursionMarkV2) => mu (T ∩ {a : NNReal × ExcursionMarkV2 | a.1 ≤ s})) := by
    funext mu
    exact Measure.restrict_apply hT
  rw [hEq]
  exact Measure.measurable_coe (hT.inter hS)
