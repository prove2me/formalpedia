-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.mem_preimageLinearEquiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:51:32.551558+00:00
-- url     : https://prove2.me/submissions/9f66e2de-2f08-4dc5-8465-2ad3d3e3b6b3

import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
import Definitions.hex_78.hex_ea.Def_NRR_Geometry_ConvexBody_LinearImage
import Theorems.hex_54.hex_ae.Thm_NRR_Geometry_ConvexBody_preimageLinearEquiv_carrier
import Theorems.hex_cd.hex_d2.Thm_NRR_Geometry_ConvexBody_coe_mk
import Theorems.hex_aa.hex_2e.Thm_NRR_Geometry_ConvexBody_mem_carrier
import Theorems.hex_81.hex_90.Thm_NRR_Geometry_ConvexBody_mem_coe
attribute [local simp] NRR.Geometry.ConvexBody.coe_mk
attribute [local simp] NRR.Geometry.ConvexBody.mem_carrier
attribute [local simp] NRR.Geometry.ConvexBody.mem_coe


attribute [local simp] NRR.Geometry.ConvexBody.preimageLinearEquiv_carrier

set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
namespace NRR.Geometry.ConvexBody
theorem _root_.solution (K : ConvexBody F) (e : E ≃L[ℝ] F) (x : E) :
    x ∈ (K.preimageLinearEquiv e : Set E) ↔ e x ∈ (K : Set F) := by
  rw [preimageLinearEquiv_carrier]; rfl
end NRR.Geometry.ConvexBody
