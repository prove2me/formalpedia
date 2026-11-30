-- Prove2me | solution 1 for SoberonConvexBody.SphereGeometry.coordinateReflection_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:02:24.127665+00:00
-- url     : https://prove2.me/submissions/0c8d38e6-05b8-4ce6-beb2-97c6645f0e13

import Definitions.hex_79.hex_69.Def_SoberonConvexBody_TensorDefs
import Definitions.hex_b5.hex_72.Def_SoberonConvexBody_SphereMeasure

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.SphereGeometry
open Set MeasureTheory
open scoped Pointwise BigOperators
namespace SoberonConvexBody.SphereGeometry
theorem _root_.solution (i j : Fin 4) (x : V) :
    coordinateReflection i x j = if j = i then -x j else x j := rfl
end SoberonConvexBody.SphereGeometry
