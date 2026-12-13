-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.excursionInfiniteSetMeasurableV1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:26:32.518363+00:00
-- url     : https://prove2.me/submissions/26fc405c-9639-4650-af10-1cb671f7facc

import Mathlib
import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06
theorem solution (h : Measurable excursionLifetimeV2) : MeasurableSet {z : ExcursionMarkV2 | excursionLifetimeV2 z = Top.top} := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold ExcursionMarkV2; try unfold excursionLifetimeV2; try unfold Top.top; first | fun_prop | continuity | measurability | simp_all | aesop)
