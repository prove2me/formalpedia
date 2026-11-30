-- Prove2me | Definitions.hex_34.hex_c7.Def_NRR_Geometry_HalfspaceFiniteIntersectionAreaContinuity
-- name    : NRR_Geometry_HalfspaceFiniteIntersectionAreaContinuity
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T10:59:30.493282+00:00
-- url     : https://prove2.me/theorems/34c70817-d0c7-43c9-8155-91b865efe75e
-- title:
--   Halfspace Finite Intersection Area Continuity
-- statement:
--   Definitions and structural lemmas for Halfspace Finite Intersection Area Continuity, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/HalfspaceFiniteIntersectionAreaContinuity.lean

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_43.hex_f6.Def_NRR_Geometry_ConvexBody_HalfspaceCut
import Definitions.hex_0e.hex_69.Def_NRR_HalfSpace
import Definitions.hex_78.hex_8b.Def_NRR_HalfSpaceCutArea
import Definitions.hex_6c.hex_f8.Def_NRR_HalfSpaceCutAreaContinuity
set_option autoImplicit true
open MeasureTheory
open scoped RealInnerProductSpace
namespace NRR.Geometry.ConvexBody
variable {ι : Type*}
def finiteHalfspaceIntersection
    (K : ConvexBody Plane) (u : ι → Plane) (c : ι → ℝ) : Set Plane :=
  (K : Set Plane) ∩ ⋂ i, Geometry.lowerClosedHalfspace (u i) (c i)
noncomputable def finiteHalfspaceIntersectionArea
    (K : ConvexBody Plane) (u : ι → Plane) (c : ι → ℝ) : ℝ :=
  (volume (finiteHalfspaceIntersection K u c)).toReal
end NRR.Geometry.ConvexBody


