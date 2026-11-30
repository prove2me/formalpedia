-- Prove2me | Definitions.hex_b7.hex_f4.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionIter
-- name    : NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionIter
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T20:03:06.054951+00:00
-- url     : https://prove2.me/theorems/b7f4e9cc-54e9-5384-bd53-7bcbc1421d2c
-- title:
--   Barycentric Subdivision Iter
-- statement:
--   Definitions and structural lemmas for Barycentric Subdivision Iter, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionIter.lean

import Definitions.hex_1d.hex_d0.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionChainHomotopy
import Mathlib
set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
namespace SphereOddDegree
namespace AffineBarycentricSubdivision
set_option linter.deprecated false
noncomputable def barycentricSubdivisionIterChainMap
    (R : Type) [CommRing R] (X : TopCat.{0}) (N : ℕ) :
    singularChainComplex R X ⟶ singularChainComplex R X :=
  match N with
  | 0 => 𝟙 _
  | N + 1 => barycentricSubdivisionChainMap R X ≫ barycentricSubdivisionIterChainMap R X N
noncomputable def barycentricSubdivisionIterLinearMap
    (R : Type) [CommRing R] (X : TopCat.{0}) (N n : ℕ) :
    singularChainGroup R X n →ₗ[R] singularChainGroup R X n :=
  ((barycentricSubdivisionIterChainMap R X N).f n).hom
noncomputable def barycentricSubdivisionIterHomotopyLinearMap
    (R : Type) [CommRing R] (X : TopCat.{0}) (N n : ℕ) :
    singularChainGroup R X n →ₗ[R] singularChainGroup R X (n + 1) :=
  match N with
  | 0 => 0
  | N + 1 => barycentricSubdivisionIterHomotopyLinearMap R X N n
      + (barycentricSubdivisionIterLinearMap R X N (n+1)) ∘ₗ
          (barycentricSubdivisionHomotopyLinearMap R X n).hom
noncomputable def barycentricSubdivisionIterHomotopyBoundaryTerm
    (R : Type) [CommRing R] (X : TopCat.{0}) (N n : ℕ)
    (c : singularChainGroup R X n) : singularChainGroup R X n :=
  match n with
  | 0 => 0
  | m + 1 => barycentricSubdivisionIterHomotopyLinearMap R X N m
      ((singularBoundary R X m).hom c)
noncomputable def barycentricSubdivisionIter_chainHomotopic_id
    (R : Type) [CommRing R] (X : TopCat.{0}) (N : ℕ) :
    Homotopy (barycentricSubdivisionIterChainMap R X N)
      (𝟙 (singularChainComplex R X)) := by
  induction N with
  | zero => exact Homotopy.refl _
  | succ N ih =>
    exact (Homotopy.comp (barycentricSubdivision_chainHomotopic_id R X) ih).trans
      (Homotopy.ofEq (Category.id_comp _))
end AffineBarycentricSubdivision
end SphereOddDegree


