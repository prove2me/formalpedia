-- Prove2me | Definitions.hex_a1.hex_df.Def_NRR_Geometry_ConvexBody_PlanarPerimeter
-- name    : NRR_Geometry_ConvexBody_PlanarPerimeter
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T10:54:30.802584+00:00
-- url     : https://prove2.me/theorems/a1df20d6-7f06-5821-be53-7b88d347ce0c
-- title:
--   Planar Perimeter
-- statement:
--   Definitions and structural lemmas for Planar Perimeter, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/PlanarPerimeter.lean

import Definitions.hex_f6.hex_1c.Def_NRR_Geometry_ConvexBody_PlanarCircle
set_option autoImplicit true
namespace NRR.Geometry
open Real MeasureTheory ConvexBody
noncomputable def planarPerimeter (K : ConvexBody Plane) : ℝ :=
  (1 / 2 : ℝ) * ∫ θ in 0..(2 * Real.pi),
    widthFunction K (circleVec θ)
end NRR.Geometry


