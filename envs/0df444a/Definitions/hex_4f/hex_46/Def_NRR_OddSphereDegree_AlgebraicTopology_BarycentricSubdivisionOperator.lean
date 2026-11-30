-- Prove2me | Definitions.hex_4f.hex_46.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionOperator
-- name    : NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionOperator
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T09:31:17.669457+00:00
-- url     : https://prove2.me/theorems/4f4660fe-565f-50a7-bfaa-b653f85e6885
-- title:
--   Barycentric Subdivision Operator
-- statement:
--   Definitions and structural lemmas for Barycentric Subdivision Operator, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionOperator.lean

import Definitions.hex_e9.hex_b3.Def_NRR_OddSphereDegree_AlgebraicTopology_AffineBarycentricSubdivision
import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct
import Definitions.hex_12.hex_84.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyChainMap
set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
open Finset
namespace SphereOddDegree
namespace AffineBarycentricSubdivision
theorem continuous_affineSubdivMapFun_coord (n : ℕ)
    (π : Equiv.Perm (Fin (n + 1))) (j : Fin (n + 1)) :
    Continuous fun x : Delta n => affineSubdivMapFun n π x j := by
  unfold affineSubdivMapFun
  apply continuous_finsetSum
  intro k _
  exact (((continuous_apply k).comp continuous_subtype_val).mul continuous_const)
theorem continuous_affineSubdivMap (n : ℕ) (π : Equiv.Perm (Fin (n + 1))) :
    Continuous (affineSubdivMap n π) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun j => continuous_affineSubdivMapFun_coord n π j
noncomputable def affineSubdivContinuousMap (n : ℕ)
    (π : Equiv.Perm (Fin (n + 1))) : C(Delta n, Delta n) :=
  ⟨affineSubdivMap n π, continuous_affineSubdivMap n π⟩
noncomputable def singularSimplexAsContinuousMap (X : TopCat.{0}) (n : ℕ)
    (σ : singularSimplices X n) : C(Delta n, X) :=
  (X.toSSetObjEquiv (Opposite.op (⦋n⦌ : SimplexCategory))) σ
noncomputable def continuousMapAsSingularSimplex (X : TopCat.{0}) (n : ℕ)
    (σ : C(Delta n, X)) : singularSimplices X n :=
  (X.toSSetObjEquiv (Opposite.op (⦋n⦌ : SimplexCategory))).symm σ
noncomputable def barycentricSubdivSimplex (X : TopCat.{0}) (n : ℕ)
    (π : Equiv.Perm (Fin (n + 1))) (σ : singularSimplices X n) :
    singularSimplices X n :=
  continuousMapAsSingularSimplex X n
    ((singularSimplexAsContinuousMap X n σ).comp (affineSubdivContinuousMap n π))
noncomputable abbrev singularChainGroup (R : Type) [CommRing R] (X : TopCat.{0}) (n : ℕ) :=
  (((singularChainComplexFunctor (ModuleCat.{0} R)).obj (ModuleCat.of R R)).obj X).X n
noncomputable def chainGenerator (R : Type) [CommRing R] (X : TopCat.{0}) (n : ℕ)
    (σ : singularSimplices X n) : singularChainGroup R X n :=
  ((Sigma.ι (fun (_ : singularSimplices X n) => ModuleCat.of R R) σ).hom (1 : R))
noncomputable def permSignCoeff (R : Type) [CommRing R] {n : ℕ}
    (π : Equiv.Perm (Fin (n + 1))) : R :=
  ((Equiv.Perm.sign π : ℤ) : R)
noncomputable def barycentricSubdivisionGenerator (R : Type) [CommRing R]
    (X : TopCat.{0}) (n : ℕ) (σ : singularSimplices X n) : singularChainGroup R X n :=
  ∑ π : Equiv.Perm (Fin (n + 1)),
    permSignCoeff R π • chainGenerator R X n (barycentricSubdivSimplex X n π σ)
noncomputable def barycentricSubdivisionGeneratorHom (R : Type) [CommRing R]
    (X : TopCat.{0}) (n : ℕ) (σ : singularSimplices X n) :
    ModuleCat.of R R ⟶ singularChainGroup R X n :=
  ModuleCat.ofHom ((LinearMap.id : R →ₗ[R] R).smulRight (barycentricSubdivisionGenerator R X n σ))
noncomputable def barycentricSubdivisionLinearMap (R : Type) [CommRing R]
    (X : TopCat.{0}) (n : ℕ) :
    singularChainGroup R X n ⟶ singularChainGroup R X n :=
  Sigma.desc fun σ : singularSimplices X n =>
    barycentricSubdivisionGeneratorHom R X n σ
noncomputable abbrev barycentricSubdivisionLinearMapℤ (X : TopCat.{0}) (n : ℕ) :
    singularChainGroup ℤ X n ⟶ singularChainGroup ℤ X n :=
  barycentricSubdivisionLinearMap ℤ X n
noncomputable abbrev barycentricSubdivisionLinearMapZMod2 (X : TopCat.{0}) (n : ℕ) :
    singularChainGroup (ZMod 2) X n ⟶ singularChainGroup (ZMod 2) X n :=
  barycentricSubdivisionLinearMap (ZMod 2) X n
noncomputable def singularBoundary (R : Type) [CommRing R] (X : TopCat.{0}) (n : ℕ) :
    singularChainGroup R X (n + 1) ⟶ singularChainGroup R X n :=
  (((singularChainComplexFunctor (ModuleCat.{0} R)).obj (ModuleCat.of R R)).obj X).d (n + 1) n
end AffineBarycentricSubdivision
end SphereOddDegree


