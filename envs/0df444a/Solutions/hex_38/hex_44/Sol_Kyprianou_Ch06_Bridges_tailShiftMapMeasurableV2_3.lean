-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.tailShiftMapMeasurableV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:26:19.844271+00:00
-- url     : https://prove2.me/submissions/8d7f17fa-5345-4e9c-b1a0-118aa9ada8c2

import Mathlib
import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set
theorem solution
    (s : NNReal) :
    Measurable (fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold ExcursionMarkV2; first | fun_prop | continuity | measurability | simp_all | aesop)
