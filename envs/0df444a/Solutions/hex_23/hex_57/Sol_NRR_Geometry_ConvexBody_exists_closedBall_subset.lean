-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.exists_closedBall_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:12:40.819491+00:00
-- url     : https://prove2.me/submissions/f9f2586c-e92a-450c-bea0-05558b0dfbaf

import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
import Definitions.hex_d7.hex_78.Def_NRR_Geometry_ConvexBody_Topology
import Definitions.hex_a9.hex_c7.Def_NRR_Geometry_ConvexBody_Interior
import Theorems.hex_5f.hex_d8.Thm_NRR_Geometry_ConvexBody_exists_ball_subset

set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [PseudoMetricSpace E] [AddCommMonoid E] [Module ℝ E]
namespace NRR.Geometry.ConvexBody
theorem _root_.solution (K : ConvexBody E) :
    ∃ x : E, ∃ r : ℝ, 0 < r ∧ Metric.closedBall x r ⊆ (K : Set E) := by
  obtain ⟨x, r, hr, hsub⟩ := K.exists_ball_subset
  refine ⟨x, r / 2, by positivity, ?_⟩
  exact (Metric.closedBall_subset_ball (by linarith)).trans hsub
end NRR.Geometry.ConvexBody
