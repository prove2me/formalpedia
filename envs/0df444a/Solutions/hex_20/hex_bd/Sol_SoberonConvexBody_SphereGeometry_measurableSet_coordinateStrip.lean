-- Prove2me | solution 1 for SoberonConvexBody.SphereGeometry.measurableSet_coordinateStrip
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:04:08.570669+00:00
-- url     : https://prove2.me/submissions/31bb7666-f33e-4c27-92ef-2d349e3b56ca

import Definitions.hex_b5.hex_72.Def_SoberonConvexBody_SphereMeasure
import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_f1.hex_2e.Def_SoberonConvexBody_SphereBounds

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.SphereGeometry
open Set MeasureTheory
open scoped Pointwise BigOperators
namespace SoberonConvexBody.SphereGeometry
theorem _root_.solution (i : Fin 4) (h : Real) :
    MeasurableSet (coordinateStrip i h) := by
  exact measurableSet_le (by fun_prop) measurable_const
end SoberonConvexBody.SphereGeometry
