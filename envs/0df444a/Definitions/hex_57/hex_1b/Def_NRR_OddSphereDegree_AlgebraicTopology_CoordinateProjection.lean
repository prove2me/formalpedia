-- Prove2me | Definitions.hex_57.hex_1b.Def_NRR_OddSphereDegree_AlgebraicTopology_CoordinateProjection
-- name    : NRR_OddSphereDegree_AlgebraicTopology_CoordinateProjection
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T14:46:11.283167+00:00
-- url     : https://prove2.me/theorems/571b26af-d55c-54c2-9d24-70921da4ff4d
-- title:
--   Coordinate Projection
-- statement:
--   Definitions and structural lemmas for Coordinate Projection, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CoordinateProjection.lean

import Definitions.hex_ee.hex_5e.Def_NRR_OddSphereDegree_AlgebraicTopology_SubordinateChains
import Mathlib
set_option autoImplicit true
open CategoryTheory AlgebraicTopology Limits
open SphereOddDegree.AffineBarycentricSubdivision
namespace SphereOddDegree
variable {R : Type} [CommRing R] {X : TopCat.{0}}
set_option linter.deprecated false
noncomputable def keepHom (R : Type) [CommRing R] (X : TopCat.{0}) {n : ℕ}
    (P : singularSimplices X n → Prop) [DecidablePred P] :
    singularChainGroup R X n ⟶ singularChainGroup R X n :=
  Sigma.desc fun σ =>
    if P σ then Sigma.ι (fun (_ : singularSimplices X n) => ModuleCat.of R R) σ else 0
end SphereOddDegree


