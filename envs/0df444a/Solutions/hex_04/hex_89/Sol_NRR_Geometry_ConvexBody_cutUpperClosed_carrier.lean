-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.cutUpperClosed_carrier
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:47:12.877058+00:00
-- url     : https://prove2.me/submissions/f6fa69af-81fd-444c-a218-7dc81a6c3905

import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
import Definitions.hex_43.hex_f6.Def_NRR_Geometry_ConvexBody_HalfspaceCut

set_option autoImplicit true
open NRR NRR.Geometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open NRR.Geometry.ConvexBody
namespace NRR.Geometry.ConvexBody
theorem _root_.solution
    (K : ConvexBody E) (u : E) (t : ℝ)
    (hInt : (interior ((K : Set E) ∩ upperClosedHalfspace u t)).Nonempty) :
    (K.cutUpperClosed u t hInt : Set E) =
      (K : Set E) ∩ upperClosedHalfspace u t := rfl
end NRR.Geometry.ConvexBody
