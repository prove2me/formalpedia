-- Prove2me | Definitions.hex_12.hex_84.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyChainMap
-- name    : NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyChainMap
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T09:25:45.947234+00:00
-- url     : https://prove2.me/theorems/12847bf1-b932-5524-82f9-47cbdb82649c
-- title:
--   Alexander Whitney Chain Map
-- statement:
--   Definitions and structural lemmas for Alexander Whitney Chain Map, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitneyChainMap.lean

import Definitions.hex_78.hex_8a.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyFaceMaps
set_option autoImplicit true
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial SimplexCategory
open SphereOddDegree.AlexanderWhitney
namespace SphereOddDegree
noncomputable def singularChainSimplicialModule (R : Type) [CommRing R] (Z : TopCat.{0}) :
    SimplicialObject (ModuleCat.{0} R) :=
  ((Limits.sigmaConst ⋙ SimplicialObject.whiskering (Type 0) (ModuleCat.{0} R)).obj
    (ModuleCat.of R R)).obj (TopCat.toSSet.obj Z)
noncomputable def cochainCoboundary (R : Type) [CommRing R] (Z : TopCat.{0}) (p : ℕ)
    (φ : singularCochainGroup R Z p) : singularCochainGroup R Z (p + 1) :=
  (((singularCochainComplexFunctor R (ModuleCat.of R R)).obj (Opposite.op Z)).d p (p + 1)).hom φ
noncomputable def cochainCast {R : Type} [CommRing R] {Z : TopCat.{0}} {m m' : ℕ}
    (h : m = m') (φ : singularCochainGroup R Z m) : singularCochainGroup R Z m' :=
  (eqToHom (by rw [h]) :
      (((singularChainComplexFunctor (ModuleCat.{0} R)).obj (ModuleCat.of R R)).obj Z).X m'
        ⟶ (((singularChainComplexFunctor (ModuleCat.{0} R)).obj (ModuleCat.of R R)).obj Z).X m)
    ≫ φ
noncomputable def awCastSimplex (X : TopCat.{0}) (p q : ℕ)
    (σ : (TopCat.toSSet.obj X).obj (Opposite.op (⦋p + q + 1⦌ : SimplexCategory))) :
    (TopCat.toSSet.obj X).obj (Opposite.op (⦋p + 1 + q⦌ : SimplexCategory)) :=
  (TopCat.toSSet.obj X).map (awCastLeft p q).op σ
end SphereOddDegree


