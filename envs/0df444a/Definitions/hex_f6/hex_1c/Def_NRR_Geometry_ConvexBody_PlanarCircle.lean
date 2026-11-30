-- Prove2me | Definitions.hex_f6.hex_1c.Def_NRR_Geometry_ConvexBody_PlanarCircle
-- name    : NRR_Geometry_ConvexBody_PlanarCircle
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T10:53:45.922476+00:00
-- url     : https://prove2.me/theorems/f61c4a53-cf0c-4cd1-a9d0-d4e45a0c8318
-- title:
--   Planar Circle
-- statement:
--   Definitions and structural lemmas for Planar Circle, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/PlanarCircle.lean

import Definitions.hex_76.hex_ca.Def_NRR_Geometry_ConvexBody_WidthContinuity
set_option autoImplicit true
namespace NRR.Geometry
open Real MeasureTheory
abbrev Plane := EuclideanSpace ℝ (Fin 2)
noncomputable def circleVec (θ : ℝ) : Plane := !₂[Real.cos θ, Real.sin θ]
end NRR.Geometry


