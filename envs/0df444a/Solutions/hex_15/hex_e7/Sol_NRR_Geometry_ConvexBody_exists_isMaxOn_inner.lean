-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.exists_isMaxOn_inner
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T11:49:26.70115+00:00
-- url     : https://prove2.me/submissions/9c0c3103-6992-4743-bb7b-5c0f2a5aaa8e

import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
import Definitions.hex_d7.hex_78.Def_NRR_Geometry_ConvexBody_Topology
import Definitions.hex_5e.hex_c5.Def_NRR_Geometry_ConvexBody_SupportFunction
import Theorems.hex_66.hex_49.Thm_NRR_Geometry_ConvexBody_isCompact
import Theorems.hex_73.hex_b8.Thm_NRR_Geometry_ConvexBody_nonempty


set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace NRR.Geometry.ConvexBody
theorem _root_.solution (K : ConvexBody E) (u : E) :
    ∃ x ∈ (K : Set E), IsMaxOn (fun y : E => (inner ℝ y u : ℝ)) (K : Set E) x :=
  K.isCompact.exists_isMaxOn K.nonempty (by fun_prop)
end NRR.Geometry.ConvexBody
