-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.supportFunction_imageLinearEquiv_adjoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:34:52.871987+00:00
-- url     : https://prove2.me/submissions/9657428e-abe1-421b-b595-c401a17a2266

import Definitions.hex_07.hex_e9.Def_NRR_Geometry_ConvexBody_SupportFunctionBasic
import Definitions.hex_24.hex_82.Def_NRR_Geometry_ConvexBody_SupportFunctionTransform
import Theorems.hex_d6.hex_d0.Thm_NRR_Geometry_ConvexBody_supportFunction_imageLinearEquiv


set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
namespace NRR.Geometry.ConvexBody
theorem _root_.solution
    [CompleteSpace E] [CompleteSpace F]
    (K : ConvexBody E) (e : E ≃L[ℝ] F) (u : F) :
    supportFunction (K.imageLinearEquiv e) u =
      supportFunction K (ContinuousLinearMap.adjoint (e : E →L[ℝ] F) u) :=
  K.supportFunction_imageLinearEquiv e u
end NRR.Geometry.ConvexBody
