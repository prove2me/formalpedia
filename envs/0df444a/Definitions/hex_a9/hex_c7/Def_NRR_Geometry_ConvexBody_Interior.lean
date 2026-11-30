-- Prove2me | Definitions.hex_a9.hex_c7.Def_NRR_Geometry_ConvexBody_Interior
-- name    : NRR_Geometry_ConvexBody_Interior
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T10:47:50.278206+00:00
-- url     : https://prove2.me/theorems/a9c7dbc9-978b-462e-a5e2-61d69f996e48
-- title:
--   Interior
-- statement:
--   Definitions and structural lemmas for Interior, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/Interior.lean

import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
import Definitions.hex_d7.hex_78.Def_NRR_Geometry_ConvexBody_Topology
import Theorems.hex_83.hex_5a.Thm_NRR_Geometry_ConvexBody_interior_nonempty

set_option autoImplicit true
namespace NRR.Geometry
namespace ConvexBody
section Topological
variable {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
theorem exists_interior_point (K : ConvexBody E) :
    ∃ x, x ∈ interior (K : Set E) :=
  K.interior_nonempty
open Classical in
/-- A chosen interior point of a convex body. -/
noncomputable def choose_interior_point (K : ConvexBody E) : E :=
  K.exists_interior_point.choose
end Topological
section Metric
variable {E : Type*} [PseudoMetricSpace E] [AddCommMonoid E] [Module ℝ E]
end Metric
end ConvexBody
end NRR.Geometry


