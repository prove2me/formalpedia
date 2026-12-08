-- Prove2me | solution 2 for SoberonConvexBody.ShellBounds.measurable_direction
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:05:50.816483+00:00
-- url     : https://prove2.me/submissions/a31d44f6-70f1-4cf8-aa41-27f2f3193643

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
theorem solution : Measurable direction := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold direction; first | fun_prop | continuity | measurability | simp_all | aesop)
