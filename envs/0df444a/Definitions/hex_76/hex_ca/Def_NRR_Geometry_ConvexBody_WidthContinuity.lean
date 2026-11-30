-- Prove2me | Definitions.hex_76.hex_ca.Def_NRR_Geometry_ConvexBody_WidthContinuity
-- name    : NRR_Geometry_ConvexBody_WidthContinuity
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T10:52:36.988936+00:00
-- url     : https://prove2.me/theorems/76ca0021-b061-45f7-ae20-aeeaaca81a3b
-- title:
--   Width Continuity
-- statement:
--   Definitions and structural lemmas for Width Continuity, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/WidthContinuity.lean

import Definitions.hex_eb.hex_b5.Def_NRR_Geometry_ConvexBody_Width
import Definitions.hex_4b.hex_91.Def_NRR_Geometry_ConvexBody_SupportFunctionContinuity
set_option autoImplicit true
namespace NRR.Geometry
namespace ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
end ConvexBody
end NRR.Geometry


