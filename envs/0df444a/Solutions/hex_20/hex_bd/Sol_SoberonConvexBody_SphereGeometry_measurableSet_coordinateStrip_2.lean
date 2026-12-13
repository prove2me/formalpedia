-- Prove2me | solution 2 for SoberonConvexBody.SphereGeometry.measurableSet_coordinateStrip
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:26:09.232161+00:00
-- url     : https://prove2.me/submissions/928d59f3-b70e-4fce-b5f2-988ad44695b2

import Mathlib
import Definitions.hex_b5.hex_72.Def_SoberonConvexBody_SphereMeasure
import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_f1.hex_2e.Def_SoberonConvexBody_SphereBounds
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.SphereGeometry
open Set MeasureTheory
open scoped Pointwise BigOperators
theorem solution (i : Fin 4) (h : Real) :
    MeasurableSet (coordinateStrip i h) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold coordinateStrip; first | fun_prop | continuity | measurability | simp_all | aesop)
