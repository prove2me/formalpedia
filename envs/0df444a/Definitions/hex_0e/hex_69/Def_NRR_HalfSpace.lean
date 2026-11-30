-- Prove2me | Definitions.hex_0e.hex_69.Def_NRR_HalfSpace
-- name    : NRR_HalfSpace
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T10:56:05.412336+00:00
-- url     : https://prove2.me/theorems/0e697df9-8072-4f1a-9f07-f4cb5b1e0910
-- title:
--   Half Space
-- statement:
--   Definitions and structural lemmas for Half Space, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/HalfSpace.lean

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_43.hex_f6.Def_NRR_Geometry_ConvexBody_HalfspaceCut
set_option autoImplicit true
open NRR
open scoped RealInnerProductSpace
namespace NRR.Halfspace
def of (u : E2) (c : ℝ) : Set E2 :=
  Geometry.lowerClosedHalfspace u c
end NRR.Halfspace
namespace NRR.Geometry.ConvexBody
noncomputable def interHalfspace
    (K : ConvexBody Plane) (u : Plane) (c : ℝ)
    (hInt : (interior ((K : Set Plane) ∩ NRR.Halfspace.of u c)).Nonempty) :
    ConvexBody Plane :=
  K.cutLowerClosed u c hInt
end NRR.Geometry.ConvexBody


