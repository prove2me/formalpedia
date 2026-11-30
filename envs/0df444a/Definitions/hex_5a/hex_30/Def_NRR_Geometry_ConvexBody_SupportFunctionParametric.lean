-- Prove2me | Definitions.hex_5a.hex_30.Def_NRR_Geometry_ConvexBody_SupportFunctionParametric
-- name    : NRR_Geometry_ConvexBody_SupportFunctionParametric
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T10:51:20.04674+00:00
-- url     : https://prove2.me/theorems/5a30daaf-0f47-4789-81cf-6dff3dde683c
-- title:
--   Support Function Parametric
-- statement:
--   Definitions and structural lemmas for Support Function Parametric, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/SupportFunctionParametric.lean

import Definitions.hex_4b.hex_91.Def_NRR_Geometry_ConvexBody_SupportFunctionContinuity
set_option autoImplicit true
namespace NRR.Geometry
namespace ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {α : Type*} [TopologicalSpace α]
def SupportFunctionContinuousFamily (K : α → ConvexBody E) : Prop :=
  Continuous fun p : α × E => supportFunction (K p.1) p.2
end ConvexBody
end NRR.Geometry


