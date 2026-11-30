-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.supportFunction_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:48:57.619102+00:00
-- url     : https://prove2.me/submissions/4cba3b6b-1886-44a0-a7ef-01e3ff96fe1b

import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
import Definitions.hex_d7.hex_78.Def_NRR_Geometry_ConvexBody_Topology
import Definitions.hex_5e.hex_c5.Def_NRR_Geometry_ConvexBody_SupportFunction
import Theorems.hex_73.hex_b8.Thm_NRR_Geometry_ConvexBody_nonempty


set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace NRR.Geometry.ConvexBody
theorem _root_.solution (K : ConvexBody E) {u : E} {a : ℝ}
    (ha : ∀ x ∈ (K : Set E), (inner ℝ x u : ℝ) ≤ a) :
    supportFunction K u ≤ a := by
  refine csSup_le (K.nonempty.image _) ?_
  rintro b ⟨x, hx, rfl⟩
  exact ha x hx
end NRR.Geometry.ConvexBody
