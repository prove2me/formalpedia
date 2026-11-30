-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.mem_imageLinearIsometryEquiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:44:37.706908+00:00
-- url     : https://prove2.me/submissions/5d48ac79-a137-4543-9cbf-699a067330dd

import Definitions.hex_07.hex_e9.Def_NRR_Geometry_ConvexBody_SupportFunctionBasic
import Definitions.hex_24.hex_82.Def_NRR_Geometry_ConvexBody_SupportFunctionTransform
import Theorems.hex_e9.hex_a3.Thm_NRR_Geometry_ConvexBody_mem_imageLinearEquiv
attribute [local simp] NRR.Geometry.ConvexBody.mem_imageLinearEquiv



set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
namespace NRR.Geometry.ConvexBody
theorem _root_.solution (K : ConvexBody E) (e : E ≃ₗᵢ[ℝ] F) (y : F) :
    y ∈ (K.imageLinearIsometryEquiv e : Set F) ↔ e.symm y ∈ (K : Set E) := by
  rw [imageLinearIsometryEquiv, mem_imageLinearEquiv]
  rfl
end NRR.Geometry.ConvexBody
