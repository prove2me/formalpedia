-- Prove2me | Definitions.hex_78.hex_8b.Def_NRR_HalfSpaceCutArea
-- name    : NRR_HalfSpaceCutArea
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T10:55:53.187781+00:00
-- url     : https://prove2.me/theorems/788b808d-df9b-55ba-8420-5f1d4d0cb5c7
-- title:
--   Half Space Cut Area
-- statement:
--   Definitions and structural lemmas for Half Space Cut Area, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/HalfSpaceCutArea.lean

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_43.hex_f6.Def_NRR_Geometry_ConvexBody_HalfspaceCut
set_option autoImplicit true
open MeasureTheory
open scoped RealInnerProductSpace
namespace NRR.Geometry.ConvexBody
noncomputable def cutAreaLower
    (K : ConvexBody Plane) (u : Plane) (c : ℝ) : ℝ :=
  (volume ((K : Set Plane) ∩ Geometry.lowerClosedHalfspace u c)).toReal
noncomputable def cutAreaUpper
    (K : ConvexBody Plane) (u : Plane) (c : ℝ) : ℝ :=
  (volume ((K : Set Plane) ∩ Geometry.upperClosedHalfspace u c)).toReal
noncomputable def cutArea := cutAreaLower
end NRR.Geometry.ConvexBody


