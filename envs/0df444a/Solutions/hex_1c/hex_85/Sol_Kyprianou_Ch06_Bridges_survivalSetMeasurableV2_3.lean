-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.survivalSetMeasurableV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:28:13.788274+00:00
-- url     : https://prove2.me/submissions/c54b22af-8cc2-48ad-88d9-7bcfb87a4f89

import Mathlib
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
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold life; first | fun_prop | continuity | measurability | simp_all | aesop)
