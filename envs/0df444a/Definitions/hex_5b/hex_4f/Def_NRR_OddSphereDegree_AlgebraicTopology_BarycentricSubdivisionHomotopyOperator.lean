-- Prove2me | Definitions.hex_5b.hex_4f.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionHomotopyOperator
-- name    : NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionHomotopyOperator
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T14:28:22.450427+00:00
-- url     : https://prove2.me/theorems/5b4fbcbc-e0ea-511d-92b5-f85e2394fa74
-- title:
--   Barycentric Subdivision Homotopy Operator
-- statement:
--   Definitions and structural lemmas for Barycentric Subdivision Homotopy Operator, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/BarycentricSubdivisionHomotopyOperator.lean

import Definitions.hex_f8.hex_ea.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionCone
import Mathlib
set_option autoImplicit true
open scoped BigOperators
open CategoryTheory AlgebraicTopology Simplicial SimplexCategory Limits
open Finset
namespace SphereOddDegree
namespace AffineBarycentricSubdivision
noncomputable def singularChainMap (R : Type) [CommRing R] {X Y : TopCat.{0}}
    (f : X ⟶ Y) (n : ℕ) :
    singularChainGroup R X n ⟶ singularChainGroup R Y n :=
  (((singularChainComplexFunctor (ModuleCat.{0} R)).obj (ModuleCat.of R R)).map f).f n
noncomputable def pushSimplex {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ)
    (σ : singularSimplices X n) : singularSimplices Y n :=
  (TopCat.toSSet.map f).app (Opposite.op (SimplexCategory.mk n)) σ
noncomputable def deltaBarycenter (n : ℕ) : Delta n :=
  stdSimplex.barycenter (X := Fin (n + 1)) (𝕜 := ℝ)
noncomputable def stdSimplexIdSingularSimplex (n : ℕ) :
    singularSimplices (TopCat.of (Delta n)) n :=
  continuousMapAsSingularSimplex (TopCat.of (Delta n)) n (ContinuousMap.id (Delta n))
noncomputable def pushUniversalHom (R : Type) [CommRing R] (X : TopCat.{0}) (n : ℕ)
    (T : singularChainGroup R (TopCat.of (Delta n)) (n + 1))
    (σ : singularSimplices X n) :
    ModuleCat.of R R ⟶ singularChainGroup R X (n + 1) :=
  ModuleCat.ofHom
    { toFun := fun r =>
        r • (singularChainMap R (TopCat.ofHom (singularSimplexAsContinuousMap X n σ)) (n + 1)).hom T
      map_add' := fun r s => add_smul r s _
      map_smul' := fun a r => mul_smul a r _ }
noncomputable def homotopyFromUniversal (R : Type) [CommRing R] (X : TopCat.{0}) (n : ℕ)
    (T : singularChainGroup R (TopCat.of (Delta n)) (n + 1)) :
    singularChainGroup R X n ⟶ singularChainGroup R X (n + 1) :=
  Sigma.desc (pushUniversalHom R X n T)
noncomputable def barycentricHomotopyUniversal (R : Type) [CommRing R] (n : ℕ) :
    singularChainGroup R (TopCat.of (Delta n)) (n + 1) :=
  match n with
  | 0 =>
      (coneLinearMap R 0 0 (deltaBarycenter 0)).hom
        (chainGenerator R (TopCat.of (Delta 0)) 0 (stdSimplexIdSingularSimplex 0)
          - (barycentricSubdivisionLinearMap R (TopCat.of (Delta 0)) 0).hom
              (chainGenerator R (TopCat.of (Delta 0)) 0 (stdSimplexIdSingularSimplex 0)))
  | m + 1 =>
      (coneLinearMap R (m + 1) (m + 1) (deltaBarycenter (m + 1))).hom
        (chainGenerator R (TopCat.of (Delta (m + 1))) (m + 1) (stdSimplexIdSingularSimplex (m + 1))
          - (barycentricSubdivisionLinearMap R (TopCat.of (Delta (m + 1))) (m + 1)).hom
              (chainGenerator R (TopCat.of (Delta (m + 1))) (m + 1)
                (stdSimplexIdSingularSimplex (m + 1)))
          - (homotopyFromUniversal R (TopCat.of (Delta (m + 1))) m
                (barycentricHomotopyUniversal R m)).hom
              ((singularBoundary R (TopCat.of (Delta (m + 1))) m).hom
                (chainGenerator R (TopCat.of (Delta (m + 1))) (m + 1)
                  (stdSimplexIdSingularSimplex (m + 1)))))
noncomputable def barycentricSubdivisionHomotopyLinearMap (R : Type) [CommRing R]
    (X : TopCat.{0}) (n : ℕ) :
    singularChainGroup R X n ⟶ singularChainGroup R X (n + 1) :=
  homotopyFromUniversal R X n (barycentricHomotopyUniversal R n)
end AffineBarycentricSubdivision
end SphereOddDegree


