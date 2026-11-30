-- Prove2me | Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct
-- name    : NRR_OddSphereDegree_AlgebraicTopology_CupProduct
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T01:15:14.951055+00:00
-- url     : https://prove2.me/theorems/9e915efa-2404-5e72-bb24-6bdf801d9718
-- title:
--   Cup Product
-- statement:
--   Definitions and structural lemmas for Cup Product, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CupProduct.lean

import Definitions.hex_df.hex_d6.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitney
set_option autoImplicit true
open CategoryTheory AlgebraicTopology Limits SphereOddDegree.AlexanderWhitney
namespace SphereOddDegree
abbrev singularSimplices (Z : TopCat.{0}) (n : ℕ) :=
  (TopCat.toSSet.obj Z).obj (Opposite.op (SimplexCategory.mk n))
abbrev singularCochainGroup (R : Type) [CommRing R] (Z : TopCat.{0}) (p : ℕ) :=
  (((singularChainComplexFunctor (ModuleCat.{0} R)).obj (ModuleCat.of R R)).obj Z).X p
    ⟶ ModuleCat.of R R
noncomputable def cochainEval {R : Type} [CommRing R] {Z : TopCat.{0}} (p : ℕ)
    (φ : singularCochainGroup R Z p) (τ : singularSimplices Z p) : R :=
  φ.hom ((Sigma.ι (fun (_ : singularSimplices Z p) => ModuleCat.of R R) τ).hom (1 : R))
noncomputable def cochainCup {R : Type} [CommRing R] {Z : TopCat.{0}} (p q : ℕ)
    (φ : singularCochainGroup R Z p) (ψ : singularCochainGroup R Z q) :
    singularCochainGroup R Z (p + q) :=
  Sigma.desc (fun (σ : singularSimplices Z (p + q)) =>
    ModuleCat.ofHom ((cochainEval p φ (frontSimplex Z p q σ)
      * cochainEval q ψ (backSimplex Z p q σ)) • (LinearMap.id : R →ₗ[R] R)))
noncomputable def cochainPullback {R : Type} [CommRing R] {X Y : TopCat.{0}}
    (f : X ⟶ Y) (p : ℕ) (φ : singularCochainGroup R Y p) : singularCochainGroup R X p :=
  (((singularCochainComplexFunctor R (ModuleCat.of R R)).map f.op).f p).hom φ
noncomputable def cochainOne {R : Type} [CommRing R] {Z : TopCat.{0}} :
    singularCochainGroup R Z 0 :=
  Sigma.desc (fun _ => 𝟙 (ModuleCat.of R R))
noncomputable def cochainPow {R : Type} [CommRing R] {Z : TopCat.{0}}
    (φ : singularCochainGroup R Z 1) : (n : ℕ) → singularCochainGroup R Z n
  | 0 => cochainOne
  | (n + 1) => cochainCup n 1 (cochainPow φ n) φ
noncomputable abbrev cochainCupZMod2 {Z : TopCat.{0}} (p q : ℕ)
    (φ : singularCochainGroup (ZMod 2) Z p) (ψ : singularCochainGroup (ZMod 2) Z q) :
    singularCochainGroup (ZMod 2) Z (p + q) :=
  cochainCup p q φ ψ
noncomputable abbrev cochainOneZMod2 {Z : TopCat.{0}} :
    singularCochainGroup (ZMod 2) Z 0 :=
  cochainOne
noncomputable abbrev cochainPowZMod2 {Z : TopCat.{0}}
    (φ : singularCochainGroup (ZMod 2) Z 1) (n : ℕ) :
    singularCochainGroup (ZMod 2) Z n :=
  cochainPow φ n
end SphereOddDegree


