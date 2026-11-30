-- Prove2me | solution 1 for SoberonConvexBody.SphereGeometry.absCoordinateProduct_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:56:56.676444+00:00
-- url     : https://prove2.me/submissions/e336ed5f-8bee-48cb-9457-e148b86c15ce

import Definitions.hex_79.hex_69.Def_SoberonConvexBody_TensorDefs
import Definitions.hex_b5.hex_72.Def_SoberonConvexBody_SphereMeasure

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.SphereGeometry
open Set MeasureTheory
open scoped Pointwise BigOperators
namespace SoberonConvexBody.SphereGeometry
theorem _root_.solution (I : Finset (Fin 4)) (u : UnitSphere) :
    0 <= absCoordinateProduct I u := by
  exact Finset.prod_nonneg (fun i _ => abs_nonneg ((u : V) i))
end SoberonConvexBody.SphereGeometry
