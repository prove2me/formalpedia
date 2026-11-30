-- Prove2me | Definitions.hex_a2.hex_6f.Def_NRR_Geometry_ConvexBody_WidthIdentities
-- name    : NRR_Geometry_ConvexBody_WidthIdentities
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T12:44:28.836749+00:00
-- url     : https://prove2.me/theorems/a26fab8c-34d0-5f9c-8ac5-30b7ad02bb01
-- title:
--   Width Identities
-- statement:
--   Definitions and structural lemmas for Width Identities, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/WidthIdentities.lean

import Definitions.hex_eb.hex_b5.Def_NRR_Geometry_ConvexBody_Width
import Definitions.hex_24.hex_82.Def_NRR_Geometry_ConvexBody_SupportFunctionTransform
set_option autoImplicit true
namespace NRR.Geometry
namespace ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
end ConvexBody
end NRR.Geometry


