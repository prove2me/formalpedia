-- Prove2me | Definitions.hex_4b.hex_91.Def_NRR_Geometry_ConvexBody_SupportFunctionContinuity
-- name    : NRR_Geometry_ConvexBody_SupportFunctionContinuity
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T10:50:14.258317+00:00
-- url     : https://prove2.me/theorems/4b91042b-0d57-5bb6-8462-e3ecd21532a8
-- title:
--   Support Function Continuity
-- statement:
--   Definitions and structural lemmas for Support Function Continuity, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/SupportFunctionContinuity.lean

import Definitions.hex_07.hex_e9.Def_NRR_Geometry_ConvexBody_SupportFunctionBasic
set_option autoImplicit true
set_option linter.unusedVariables false
namespace NRR.Geometry
namespace ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
end ConvexBody
end NRR.Geometry


