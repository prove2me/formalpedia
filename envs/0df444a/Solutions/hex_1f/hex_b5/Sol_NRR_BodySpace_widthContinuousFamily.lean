-- Prove2me | solution 1 for NRR.BodySpace.widthContinuousFamily
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:50:03.911868+00:00
-- url     : https://prove2.me/submissions/edc8e913-b188-4ce3-93e3-34a5659cf4be

import Mathlib
import Definitions.hex_f9.hex_8f.Def_NRR_BodySpace_PositiveArea
import Definitions.hex_5a.hex_30.Def_NRR_Geometry_ConvexBody_SupportFunctionParametric
import Definitions.hex_d8.hex_4e.Def_NRR_Geometry_ConvexBody_WidthFamilies
import Definitions.hex_83.hex_7c.Def_NRR_BodySpace_SupportWidthContinuity
import Theorems.hex_f9.hex_28.Thm_NRR_Geometry_ConvexBody_SupportFunctionContinuousFamily_of_continuous
import Theorems.hex_4f.hex_b2.Thm_NRR_Geometry_ConvexBody_WidthContinuousFamily_of_continuous
import Theorems.hex_18.hex_c0.Thm_NRR_BodySpace_continuous_toGeometryConvexBody


set_option autoImplicit true
open MeasureTheory Metric Filter Topology
open NRR.Geometry
open NRR
open NRR.BodySpace
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
namespace NRR.BodySpace
theorem _root_.solution
    (hA : 0 < A) :
    Geometry.ConvexBody.WidthContinuousFamily
      (fun C : BodySpace K A => C.toGeometryConvexBody hA) :=
  Geometry.ConvexBody.WidthContinuousFamily.of_continuous
    (BodySpace.continuous_toGeometryConvexBody hA)
end NRR.BodySpace
