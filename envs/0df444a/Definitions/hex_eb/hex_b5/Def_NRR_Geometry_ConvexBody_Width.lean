-- Prove2me | Definitions.hex_eb.hex_b5.Def_NRR_Geometry_ConvexBody_Width
-- name    : NRR_Geometry_ConvexBody_Width
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T10:50:51.656855+00:00
-- url     : https://prove2.me/theorems/ebb578df-5811-40fc-b49b-2b1adc1c7ead
-- title:
--   Width
-- statement:
--   Definitions and structural lemmas for Width, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/Width.lean

import Definitions.hex_5e.hex_c5.Def_NRR_Geometry_ConvexBody_SupportFunction
import Definitions.hex_07.hex_e9.Def_NRR_Geometry_ConvexBody_SupportFunctionBasic
set_option autoImplicit true
namespace NRR.Geometry
namespace ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
noncomputable def widthFunction (K : ConvexBody E) (u : E) : ℝ :=
  supportFunction K u + supportFunction K (-u)
end ConvexBody
end NRR.Geometry


