-- Prove2me | Definitions.hex_df.hex_d6.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitney
-- name    : NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitney
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T00:56:07.92157+00:00
-- url     : https://prove2.me/theorems/dfd66f7c-9201-41b9-b0f2-9aab61f17246
-- title:
--   Alexander Whitney
-- statement:
--   Definitions and structural lemmas for Alexander Whitney, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/AlexanderWhitney.lean

import Definitions.hex_22.hex_52.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProductScaffolding
import Mathlib.Data.Finset.NatAntidiagonal
import Theorems.hex_bd.hex_c3.Thm_P2M_SphereOddDegree___up_nat_cd9fe0aa319d
import Theorems.hex_c2.hex_40.Thm_P2M_SphereOddDegree_singularChain__map_id_551dc785c725
import Theorems.hex_aa.hex_09.Thm_P2M_SphereOddDegree_singularHomology__map_id_d5c60d7198fc
import Theorems.hex_bb.hex_ca.Thm_SphereOddDegree_singularCochainComplexFunctor_map_id
import Theorems.hex_30.hex_65.Thm_SphereOddDegree_singularCochainTensorSquareMap_id
import Theorems.hex_12.hex_4a.Thm_SphereOddDegree_singularCohomologyFunctor_map_id
attribute [local simp] P2M_SphereOddDegree___up_nat_cd9fe0aa319d
attribute [local simp] P2M_SphereOddDegree_singularChain__map_id_551dc785c725
attribute [local simp] P2M_SphereOddDegree_singularHomology__map_id_d5c60d7198fc
attribute [local simp] SphereOddDegree.singularCochainComplexFunctor_map_id
attribute [local simp] SphereOddDegree.singularCochainTensorSquareMap_id
attribute [local simp] SphereOddDegree.singularCohomologyFunctor_map_id


set_option autoImplicit true
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial SimplexCategory
namespace SphereOddDegree.AlexanderWhitney
def frontFace (p q : ℕ) : (⦋p⦌ : SimplexCategory) ⟶ ⦋p + q⦌ :=
  SimplexCategory.mkHom ⟨fun i => Fin.castLE (by lia) i, fun a b h => by
    simpa [Fin.castLE] using h⟩
def backFace (p q : ℕ) : (⦋q⦌ : SimplexCategory) ⟶ ⦋p + q⦌ :=
  SimplexCategory.mkHom ⟨fun i => ⟨i.val + p, by have := i.isLt; lia⟩, fun a b h => by
    simp only [Fin.mk_le_mk]; exact Nat.add_le_add_right h p⟩
noncomputable def frontSimplex (X : TopCat.{0}) (p q : ℕ)
    (σ : (TopCat.toSSet.obj X).obj (Opposite.op (⦋p + q⦌ : SimplexCategory))) :
    (TopCat.toSSet.obj X).obj (Opposite.op (⦋p⦌ : SimplexCategory)) :=
  (TopCat.toSSet.obj X).map (frontFace p q).op σ
noncomputable def backSimplex (X : TopCat.{0}) (p q : ℕ)
    (σ : (TopCat.toSSet.obj X).obj (Opposite.op (⦋p + q⦌ : SimplexCategory))) :
    (TopCat.toSSet.obj X).obj (Opposite.op (⦋q⦌ : SimplexCategory)) :=
  (TopCat.toSSet.obj X).map (backFace p q).op σ
def awIndex (n : ℕ) : Finset (ℕ × ℕ) := Finset.antidiagonal n
noncomputable def singularChainTensorSquare (R : Type) [CommRing R]
    (M : ModuleCat.{0} R) (X : TopCat.{0}) :
    ChainComplex (ModuleCat.{0} R) ℕ :=
  MonoidalCategory.tensorObj
    (((singularChainComplexFunctor (ModuleCat.{0} R)).obj M).obj X)
    (((singularChainComplexFunctor (ModuleCat.{0} R)).obj M).obj X)
noncomputable def singularChainTensorSquareMap (R : Type) [CommRing R]
    (M : ModuleCat.{0} R) {X Y : TopCat.{0}} (f : X ⟶ Y) :
    singularChainTensorSquare R M X ⟶ singularChainTensorSquare R M Y :=
  MonoidalCategory.tensorHom (((singularChainComplexFunctor (ModuleCat.{0} R)).obj M).map f)
    (((singularChainComplexFunctor (ModuleCat.{0} R)).obj M).map f)
noncomputable abbrev singularChainTensorSquareZMod2 (X : TopCat.{0}) :
    ChainComplex (ModuleCat.{0} (ZMod 2)) ℕ :=
  singularChainTensorSquare (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) X
noncomputable def awPair (X : TopCat.{0}) (p q : ℕ)
    (σ : (TopCat.toSSet.obj X).obj (Opposite.op (⦋p + q⦌ : SimplexCategory))) :
    (TopCat.toSSet.obj X).obj (Opposite.op (⦋p⦌ : SimplexCategory)) ×
      (TopCat.toSSet.obj X).obj (Opposite.op (⦋q⦌ : SimplexCategory)) :=
  (frontSimplex X p q σ, backSimplex X p q σ)
end SphereOddDegree.AlexanderWhitney


