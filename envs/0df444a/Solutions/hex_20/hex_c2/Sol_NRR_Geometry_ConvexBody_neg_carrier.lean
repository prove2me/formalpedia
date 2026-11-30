-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.neg_carrier
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:43:59.785646+00:00
-- url     : https://prove2.me/submissions/ea86384e-946a-4cbb-aae5-6b25e9427943

import Definitions.hex_07.hex_e9.Def_NRR_Geometry_ConvexBody_SupportFunctionBasic
import Definitions.hex_24.hex_82.Def_NRR_Geometry_ConvexBody_SupportFunctionTransform

set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
namespace NRR.Geometry.ConvexBody
theorem _root_.solution (K : ConvexBody E) :
    (K.neg : Set E) = Neg.neg '' (K : Set E) := rfl
end NRR.Geometry.ConvexBody
