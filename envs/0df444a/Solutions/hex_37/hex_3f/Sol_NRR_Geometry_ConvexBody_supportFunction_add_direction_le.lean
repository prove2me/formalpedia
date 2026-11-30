-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.supportFunction_add_direction_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:51:17.751655+00:00
-- url     : https://prove2.me/submissions/0b6695a3-5387-4602-a24b-7a6c772a964e

import Definitions.hex_5e.hex_c5.Def_NRR_Geometry_ConvexBody_SupportFunction
import Definitions.hex_18.hex_d4.Def_NRR_Geometry_ConvexBody_AffineOps
import Definitions.hex_78.hex_ea.Def_NRR_Geometry_ConvexBody_LinearImage
import Definitions.hex_07.hex_e9.Def_NRR_Geometry_ConvexBody_SupportFunctionBasic
import Theorems.hex_93.hex_a8.Thm_NRR_Geometry_ConvexBody_inner_le_supportFunction
import Theorems.hex_23.hex_57.Thm_NRR_Geometry_ConvexBody_supportFunction_le


set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
namespace NRR.Geometry.ConvexBody
theorem _root_.solution
    (K : ConvexBody E) (u v : E) :
    supportFunction K (u + v) ≤ supportFunction K u + supportFunction K v := by
  apply K.supportFunction_le
  intro x hx
  rw [inner_add_right]
  exact add_le_add (K.inner_le_supportFunction hx) (K.inner_le_supportFunction hx)
end NRR.Geometry.ConvexBody
