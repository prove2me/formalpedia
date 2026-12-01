-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.priorConfigComposeMeasurableV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T00:17:39.958936+00:00
-- url     : https://prove2.me/submissions/caa6b360-c72d-455f-b0a3-b99d95c8bf2e

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_29.hex_0d.Thm_Kyprianou_Ch06_Bridges_priorRestrictMapMeasurableV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (config : Omega → Measure (NNReal × ExcursionMarkV2)) (hConfig : Measurable config)
    (s : NNReal) :
    Measurable (fun w : Omega => (config w).restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) := by
  exact (Kyprianou.Ch06.Bridges.priorRestrictMapMeasurableV2 s).comp hConfig
