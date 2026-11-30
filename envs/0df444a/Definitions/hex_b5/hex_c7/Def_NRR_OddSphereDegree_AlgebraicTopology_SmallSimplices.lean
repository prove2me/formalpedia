-- Prove2me | Definitions.hex_b5.hex_c7.Def_NRR_OddSphereDegree_AlgebraicTopology_SmallSimplices
-- name    : NRR_OddSphereDegree_AlgebraicTopology_SmallSimplices
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T10:20:19.917334+00:00
-- url     : https://prove2.me/theorems/b5c7179f-06d6-5504-8c36-0fdae3b35f13
-- title:
--   Small Simplices
-- statement:
--   Definitions and structural lemmas for Small Simplices, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/SmallSimplices.lean

import Definitions.hex_46.hex_1a.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricBoundaryCancellation
set_option autoImplicit true
open CategoryTheory AlgebraicTopology
open SphereOddDegree.AffineBarycentricSubdivision
namespace SphereOddDegree
structure OpenCoverData (X : TopCat.{0}) where
  /-- The underlying family of subsets of `X`. -/
  sets : Set (Set X)
  /-- Each member of the family is open. -/
  isOpen_mem : ∀ U ∈ sets, IsOpen U
  /-- The family covers `X`. -/
  covers : ∀ x : X, ∃ U ∈ sets, x ∈ U
noncomputable abbrev mvSimplexMap {X : TopCat.{0}} {n : ℕ} (σ : singularSimplices X n) :
    C(Delta n, X) :=
  singularSimplexAsContinuousMap X n σ
def IsSmallSimplex {X : TopCat.{0}} (𝒰 : OpenCoverData X) {n : ℕ}
    (σ : singularSimplices X n) : Prop :=
  ∃ U ∈ 𝒰.sets, Set.range (mvSimplexMap σ) ⊆ U
end SphereOddDegree


