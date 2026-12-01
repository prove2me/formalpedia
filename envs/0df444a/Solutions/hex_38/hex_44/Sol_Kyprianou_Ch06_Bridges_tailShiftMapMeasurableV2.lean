-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.tailShiftMapMeasurableV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T00:05:16.221984+00:00
-- url     : https://prove2.me/submissions/dd1a873e-cb91-48c4-a66e-3c236920c8d7

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem solution
    (s : NNReal) :
    Measurable (fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) := by
  have h1 : Measurable (fun a : NNReal × ExcursionMarkV2 => a.1 - s) :=
    measurable_fst.sub_const s
  have h2 : Measurable (fun a : NNReal × ExcursionMarkV2 => a.2) :=
    measurable_snd
  exact Measurable.prodMk h1 h2
