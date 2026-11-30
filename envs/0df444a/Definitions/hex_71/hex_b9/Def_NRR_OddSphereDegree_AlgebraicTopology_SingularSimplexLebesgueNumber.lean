-- Prove2me | Definitions.hex_71.hex_b9.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularSimplexLebesgueNumber
-- name    : NRR_OddSphereDegree_AlgebraicTopology_SingularSimplexLebesgueNumber
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T10:26:45.634422+00:00
-- url     : https://prove2.me/theorems/71b97a21-0de0-5a26-9f36-d3651598127f
-- title:
--   Singular Simplex Lebesgue Number
-- statement:
--   Definitions and structural lemmas for Singular Simplex Lebesgue Number, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SingularSimplexLebesgueNumber.lean

import Definitions.hex_b5.hex_c7.Def_NRR_OddSphereDegree_AlgebraicTopology_SmallSimplices
import Mathlib
set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree.AffineBarycentricSubdivision
open scoped Topology
namespace SphereOddDegree
def ExistsCoverMemberContainingImage {X : TopCat.{0}} (𝒰 : OpenCoverData X) {n : ℕ}
    (σ : singularSimplices X n) (A : Set (Delta n)) : Prop :=
  ∃ U ∈ 𝒰.sets, (mvSimplexMap σ) '' A ⊆ U
end SphereOddDegree


