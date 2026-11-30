-- Prove2me | Definitions.hex_f6.hex_62.Def_NRR_Geometry_ConvexBody_Basic
-- name    : NRR_Geometry_ConvexBody_Basic
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T09:04:35.601284+00:00
-- url     : https://prove2.me/theorems/f662034b-73d3-4df0-86cf-d29ea8354c24
-- title:
--   Basic
-- statement:
--   Definitions and structural lemmas for Basic, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/Geometry/ConvexBody/Basic.lean

import Mathlib
set_option autoImplicit true
namespace NRR.Geometry
variable {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
structure ConvexBody (E : Type*) [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E] where
  /-- The underlying set of points of the convex body. -/
  carrier : Set E
  /-- The carrier is convex. -/
  convex' : Convex ℝ carrier
  /-- The carrier is compact. -/
  isCompact' : IsCompact carrier
  /-- The carrier has nonempty interior (solidity). -/
  interior_nonempty' : (interior carrier).Nonempty
namespace ConvexBody
instance : Coe (ConvexBody E) (Set E) := ⟨carrier⟩
instance : Membership E (ConvexBody E) := ⟨fun K x => x ∈ K.carrier⟩
end ConvexBody
end NRR.Geometry


