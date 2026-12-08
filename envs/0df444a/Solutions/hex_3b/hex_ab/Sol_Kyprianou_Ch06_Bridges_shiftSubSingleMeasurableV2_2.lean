-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.shiftSubSingleMeasurableV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:15:29.667055+00:00
-- url     : https://prove2.me/submissions/9da3bee1-8460-4452-bd5d-96284ccf24fc

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
open MeasureTheory Filter
open scoped NNReal
set_option autoImplicit false
theorem solution (s : NNReal) : Measurable (fun x : NNReal => x - s) := by
  first
  | fun_prop
  | continuity
  | measurability
  | (intro; fun_prop)
  | simp_all
  | aesop
