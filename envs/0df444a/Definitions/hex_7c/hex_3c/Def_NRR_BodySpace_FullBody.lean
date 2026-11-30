-- Prove2me | Definitions.hex_7c.hex_3c.Def_NRR_BodySpace_FullBody
-- name    : NRR_BodySpace_FullBody
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T22:43:26.847252+00:00
-- url     : https://prove2.me/theorems/7c3ced27-0336-5a7d-9321-60fba26a8b1a
-- title:
--   Full Body
-- statement:
--   Definitions and structural lemmas for Full Body, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/FullBody.lean

import Definitions.hex_f9.hex_8f.Def_NRR_BodySpace_PositiveArea
set_option autoImplicit true
namespace NRR
open Geometry
namespace BodySpace
noncomputable def parentAt
    (K : Geometry.ConvexBody Plane) {A : ℝ} (hAK : A ≤ K.area) :
    BodySpace K A :=
  ⟨⟨K.toMathlib, subset_rfl⟩, hAK⟩
noncomputable def full (K : Geometry.ConvexBody Plane) : BodySpace K K.area :=
  parentAt K le_rfl
end BodySpace
end NRR


