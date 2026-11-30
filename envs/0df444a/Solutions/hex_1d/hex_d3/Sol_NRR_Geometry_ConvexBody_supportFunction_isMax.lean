-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.supportFunction_isMax
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:33:48.079981+00:00
-- url     : https://prove2.me/submissions/43fdea91-9f54-4db3-b14e-3abbb8ab6440

import Definitions.hex_5e.hex_c5.Def_NRR_Geometry_ConvexBody_SupportFunction
import Definitions.hex_18.hex_d4.Def_NRR_Geometry_ConvexBody_AffineOps
import Definitions.hex_78.hex_ea.Def_NRR_Geometry_ConvexBody_LinearImage
import Definitions.hex_07.hex_e9.Def_NRR_Geometry_ConvexBody_SupportFunctionBasic
import Theorems.hex_c3.hex_b5.Thm_NRR_Geometry_ConvexBody_exists_supportPoint
import Theorems.hex_93.hex_a8.Thm_NRR_Geometry_ConvexBody_inner_le_supportFunction


set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
namespace NRR.Geometry.ConvexBody
theorem _root_.solution (K : ConvexBody E) (u : E) :
    ∃ x ∈ (K : Set E),
      (inner ℝ x u : ℝ) = supportFunction K u ∧
      ∀ y ∈ (K : Set E), (inner ℝ y u : ℝ) ≤ (inner ℝ x u : ℝ) := by
  obtain ⟨x, hx, hxeq⟩ := K.exists_supportPoint u
  refine ⟨x, hx, hxeq, fun y hy => ?_⟩
  rw [hxeq]
  exact K.inner_le_supportFunction hy
end NRR.Geometry.ConvexBody
