-- Prove2me | Definitions.hex_5e.hex_c5.Def_NRR_Geometry_ConvexBody_SupportFunction
-- name    : NRR_Geometry_ConvexBody_SupportFunction
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T10:03:57.402257+00:00
-- url     : https://prove2.me/theorems/5ec56ead-8099-58bb-b59d-977a64769728
-- title:
--   Support Function
-- statement:
--   Definitions and structural lemmas for Support Function, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/SupportFunction.lean

import Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
import Definitions.hex_d7.hex_78.Def_NRR_Geometry_ConvexBody_Topology
set_option autoImplicit true
namespace NRR.Geometry
namespace ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
noncomputable def supportFunction (K : ConvexBody E) (u : E) : ℝ :=
  sSup ((fun x : E => (inner ℝ x u : ℝ)) '' (K : Set E))
end ConvexBody
end NRR.Geometry


