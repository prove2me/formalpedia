-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.exists_point_strictly_inside_ball
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:34:35.834198+00:00
-- url     : https://prove2.me/submissions/cc5a8658-44bd-4a42-b550-4e7188f273a8

import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
import Definitions.hex_d7.hex_78.Def_NRR_Geometry_ConvexBody_Topology
import Definitions.hex_a9.hex_c7.Def_NRR_Geometry_ConvexBody_Interior
import Theorems.hex_23.hex_57.Thm_NRR_Geometry_ConvexBody_exists_closedBall_subset

set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [PseudoMetricSpace E] [AddCommMonoid E] [Module ℝ E]
namespace NRR.Geometry.ConvexBody
theorem _root_.solution (K : ConvexBody E) :
    ∃ x r, 0 < r ∧ Metric.closedBall x r ⊆ (K : Set E) :=
  K.exists_closedBall_subset
end NRR.Geometry.ConvexBody
