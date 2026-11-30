-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.imageLinearEquiv_isCompact
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:55:49.560655+00:00
-- url     : https://prove2.me/submissions/6fe72aa3-243d-4bc5-be39-ca77c4adbaa8

import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
import Definitions.hex_78.hex_ea.Def_NRR_Geometry_ConvexBody_LinearImage
import Theorems.hex_66.hex_49.Thm_NRR_Geometry_ConvexBody_isCompact


set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
namespace NRR.Geometry.ConvexBody
theorem _root_.solution (K : ConvexBody E) (e : E ≃L[ℝ] F) :
    IsCompact ((K.imageLinearEquiv e : ConvexBody F) : Set F) :=
  (K.imageLinearEquiv e).isCompact
end NRR.Geometry.ConvexBody
