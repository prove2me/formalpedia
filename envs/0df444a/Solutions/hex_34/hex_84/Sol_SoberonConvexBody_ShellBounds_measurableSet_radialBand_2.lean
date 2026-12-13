-- Prove2me | solution 2 for SoberonConvexBody.ShellBounds.measurableSet_radialBand
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:25:57.237043+00:00
-- url     : https://prove2.me/submissions/e9b6ec74-f266-4a40-8c5c-7ba5fe861fa1

import Mathlib
import Definitions.hex_55.hex_39.Def_SoberonConvexBody_GeometryCore
import Definitions.hex_f1.hex_2e.Def_SoberonConvexBody_SphereBounds
import Definitions.hex_a9.hex_ca.Def_SoberonConvexBody_ShellBounds
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
open scoped BigOperators
open SoberonConvexBody.ShellBounds
open SphereGeometry
theorem solution (a b : Real) : MeasurableSet (radialBand a b) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold radialBand; first | fun_prop | continuity | measurability | simp_all | aesop)
