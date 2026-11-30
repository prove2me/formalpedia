-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.continuous_perimeter_of_angleWidth
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T15:31:38.034076+00:00
-- url     : https://prove2.me/submissions/f32ec645-2d7c-4377-884c-ebf13ee3be2d

import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_b3.hex_49.Def_NRR_SupportFunction
import Definitions.hex_a1.hex_df.Def_NRR_Geometry_ConvexBody_PlanarPerimeter
import Definitions.hex_31.hex_26.Def_NRR_Geometry_ConvexBody_PlanarPerimeterBasic
import Definitions.hex_51.hex_fc.Def_NRR_Geometry_ConvexBody_PlanarPerimeterTransform
import Definitions.hex_52.hex_0d.Def_NRR_Geometry_ConvexBody_PlanarPerimeterMonotonicity
import Definitions.hex_03.hex_d2.Def_NRR_Geometry_ConvexBody_PlanarPerimeterContinuity
import Definitions.hex_e6.hex_2c.Def_NRR_AreaPerimeter
import Theorems.hex_30.hex_8d.Thm_NRR_Geometry_continuous_planarPerimeter_of_angleWidth


set_option autoImplicit true
open NRR
open scoped RealInnerProductSpace
open NRR NRR.Geometry NRR.Geometry.ConvexBody
namespace NRR.Geometry.ConvexBody
theorem _root_.solution
    {α : Type*} [TopologicalSpace α]
    (K : α → ConvexBody Plane)
    (hK : Geometry.AngleWidthContinuousFamily K) :
    Continuous fun a => (K a).perimeter :=
  NRR.Geometry.continuous_planarPerimeter_of_angleWidth K hK
end NRR.Geometry.ConvexBody
