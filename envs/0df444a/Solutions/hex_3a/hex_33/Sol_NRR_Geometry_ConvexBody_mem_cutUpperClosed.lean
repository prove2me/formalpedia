-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.mem_cutUpperClosed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:47:07.250538+00:00
-- url     : https://prove2.me/submissions/197a6220-b02e-439f-999a-18c10aa386ae

import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
import Definitions.hex_43.hex_f6.Def_NRR_Geometry_ConvexBody_HalfspaceCut

set_option autoImplicit true
open NRR NRR.Geometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open NRR.Geometry.ConvexBody
namespace NRR.Geometry.ConvexBody
theorem _root_.solution
    (K : ConvexBody E) (u : E) (t : ℝ)
    (hInt : (interior ((K : Set E) ∩ upperClosedHalfspace u t)).Nonempty) (x : E) :
    x ∈ (K.cutUpperClosed u t hInt : Set E) ↔
      x ∈ (K : Set E) ∧ t ≤ inner ℝ u x := Iff.rfl
end NRR.Geometry.ConvexBody
