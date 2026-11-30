-- Prove2me | Definitions.hex_22.hex_52.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProductScaffolding
-- name    : NRR_OddSphereDegree_AlgebraicTopology_CupProductScaffolding
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T23:27:00.087326+00:00
-- url     : https://prove2.me/theorems/2252b6b1-8779-4228-8c21-9c7077baaa9d
-- title:
--   Cup Product Scaffolding
-- statement:
--   Definitions and structural lemmas for Cup Product Scaffolding, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/CupProductScaffolding.lean

import Definitions.hex_8a.hex_23.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularCohomology
import Mathlib.Algebra.Homology.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Theorems.hex_c2.hex_40.Thm_P2M_SphereOddDegree_singularChain__map_id_551dc785c725
import Theorems.hex_aa.hex_09.Thm_P2M_SphereOddDegree_singularHomology__map_id_d5c60d7198fc
import Theorems.hex_bb.hex_ca.Thm_SphereOddDegree_singularCochainComplexFunctor_map_id
import Theorems.hex_12.hex_4a.Thm_SphereOddDegree_singularCohomologyFunctor_map_id
attribute [local simp] P2M_SphereOddDegree_singularChain__map_id_551dc785c725
attribute [local simp] P2M_SphereOddDegree_singularHomology__map_id_d5c60d7198fc
attribute [local simp] SphereOddDegree.singularCochainComplexFunctor_map_id
attribute [local simp] SphereOddDegree.singularCohomologyFunctor_map_id


set_option autoImplicit true
open CategoryTheory MonoidalCategory Limits
namespace SphereOddDegree
section CoeffWiring
variable {C : Type*} [Category C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C]
instance curriedTensorObj_additive (X : C) : ((curriedTensor C).obj X).Additive :=
  inferInstanceAs (tensorLeft X).Additive
instance curriedTensor_additive : (curriedTensor C).Additive := by
  refine ⟨?_⟩
  intro X Y f g
  ext Z
  simp [curriedTensor]
end CoeffWiring
instance tensorSigns_up_nat : (ComplexShape.up ℕ).TensorSigns where
  ε' := {
    toFun := fun (i : Multiplicative ℕ) => (-1 : ℤˣ) ^ (Multiplicative.toAdd i)
    map_one' := rfl
    map_mul' := fun x y => by
      change (-1 : ℤˣ) ^ (Multiplicative.toAdd x + Multiplicative.toAdd y) = _
      rw [pow_add]
  }
  rel_add p q r hpq := by
    change p + r + 1 = q + r
    have : p + 1 = q := hpq
    omega
  add_rel p q r hpq := by
    change r + p + 1 = r + q
    have : p + 1 = q := hpq
    omega
  ε'_succ := by
    rintro p _ rfl
    change (-1 : ℤˣ) ^ (p + 1) = -(-1 : ℤˣ) ^ p
    rw [pow_add, pow_one, mul_neg, mul_one]
noncomputable def singularCochainTensorSquare (R : Type) [CommRing R]
    (M : ModuleCat.{0} R) (X : TopCat.{0}ᵒᵖ) :
    CochainComplex (ModuleCat.{0} R) ℕ :=
  MonoidalCategory.tensorObj ((singularCochainComplexFunctor R M).obj X)
    ((singularCochainComplexFunctor R M).obj X)
noncomputable def singularCochainTensorSquareMap (R : Type) [CommRing R]
    (M : ModuleCat.{0} R) {X Y : TopCat.{0}ᵒᵖ} (f : X ⟶ Y) :
    singularCochainTensorSquare R M X ⟶ singularCochainTensorSquare R M Y :=
  MonoidalCategory.tensorHom ((singularCochainComplexFunctor R M).map f)
    ((singularCochainComplexFunctor R M).map f)
noncomputable abbrev singularCochainTensorSquareZMod2 (X : TopCat.{0}ᵒᵖ) :
    CochainComplex (ModuleCat.{0} (ZMod 2)) ℕ :=
  singularCochainTensorSquare (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) X
noncomputable abbrev singularCochainTensorSquareZMod2Map {X Y : TopCat.{0}ᵒᵖ}
    (f : X ⟶ Y) :
    singularCochainTensorSquareZMod2 X ⟶ singularCochainTensorSquareZMod2 Y :=
  singularCochainTensorSquareMap (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) f
end SphereOddDegree


