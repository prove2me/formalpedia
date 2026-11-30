-- Prove2me | Definitions.hex_7e.hex_d2.Def_NRR_OddSphereDegree_AlgebraicTopology_Degree
-- name    : NRR_OddSphereDegree_AlgebraicTopology_Degree
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T10:45:28.542767+00:00
-- url     : https://prove2.me/theorems/7ed20287-091f-53b4-a8ad-66fde48c9266
-- title:
--   Degree
-- statement:
--   Definitions and structural lemmas for Degree, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/AlgebraicTopology/Degree.lean

import Definitions.hex_cb.hex_9a.Def_NRR_OddSphereDegree_TopCatBridge
import Definitions.hex_e2.hex_9f.Def_NRR_OddSphereDegree_AlgebraicTopology_SingularHomologyFunctorAPI
import Definitions.hex_fe.hex_3a.Def_NRR_OddSphereDegree_AlgebraicTopology_HomotopyInvariance
import Mathlib.LinearAlgebra.Determinant
import Theorems.hex_c2.hex_40.Thm_P2M_SphereOddDegree_singularChain__map_id_551dc785c725
import Theorems.hex_aa.hex_09.Thm_P2M_SphereOddDegree_singularHomology__map_id_d5c60d7198fc
import Theorems.hex_c1.hex_af.Thm_SphereOddDegree_toTopCatSphereMap_apply
import Theorems.hex_aa.hex_91.Thm_SphereOddDegree_toTopCatSphereMap_id
import Theorems.hex_6c.hex_5a.Thm_SphereOddDegree_topCatSphereHomeomorph_apply
import Theorems.hex_a2.hex_16.Thm_SphereOddDegree_topCatSphereHomeomorph_symm_apply
import Theorems.hex_94.hex_48.Thm_SphereOddDegree_topCatSphereIso_hom_apply
import Theorems.hex_c0.hex_dd.Thm_SphereOddDegree_topCatSphereIso_inv_apply
attribute [local simp] P2M_SphereOddDegree_singularChain__map_id_551dc785c725
attribute [local simp] P2M_SphereOddDegree_singularHomology__map_id_d5c60d7198fc
attribute [local simp] SphereOddDegree.toTopCatSphereMap_apply
attribute [local simp] SphereOddDegree.toTopCatSphereMap_id
attribute [local simp] SphereOddDegree.topCatSphereHomeomorph_apply
attribute [local simp] SphereOddDegree.topCatSphereHomeomorph_symm_apply
attribute [local simp] SphereOddDegree.topCatSphereIso_hom_apply
attribute [local simp] SphereOddDegree.topCatSphereIso_inv_apply


set_option autoImplicit true
noncomputable section
open CategoryTheory
namespace SphereOddDegree
def toTopCatSphereSelfMap {n : ℕ} (f : C(Sphere n, Sphere n)) :
    TopCat.sphere.{0} n ⟶ TopCat.sphere.{0} n :=
  (topCatSphereIso n).hom ≫ TopCat.ofHom f ≫ (topCatSphereIso n).inv
@[simp]
theorem toTopCatSphereSelfMap_id (n : ℕ) :
    toTopCatSphereSelfMap (ContinuousMap.id (Sphere n)) = 𝟙 _ :=
  TopCat.hom_ext_iff.mpr rfl
def inducedOnTopHomology {n : ℕ} (f : C(Sphere n, Sphere n)) :
    End ((singularHomologyℤ n).obj (TopCat.sphere.{0} n)) :=
  (singularHomologyℤ n).map (toTopCatSphereSelfMap f)
@[simp]
theorem inducedOnTopHomology_id (n : ℕ) :
    inducedOnTopHomology (ContinuousMap.id (Sphere n)) = 𝟙 _ := by
  dsimp [inducedOnTopHomology]
  rw [toTopCatSphereSelfMap_id]
  exact (singularHomologyℤ n).map_id _
def evalAtOneℤ : (ℤ →ₗ[ℤ] ℤ) →+* ℤ where
  toFun f := f 1
  map_one' := rfl
  map_mul' f g := by
    show (f.comp g) 1 = f 1 * g 1
    simp [LinearMap.comp_apply]
  map_zero' := rfl
  map_add' _ _ := rfl
theorem endℤ_acts_by_evalAtOne (f : ℤ →ₗ[ℤ] ℤ) (x : ℤ) : f x = evalAtOneℤ f * x := by
  have h_linear : f x = x • f 1 := by rw [← map_smul, smul_eq_mul, mul_one]
  exact h_linear.trans (by rw [mul_comm]; rfl)
theorem evalAtOneℤ_bijective : Function.Bijective evalAtOneℤ := by
  constructor
  · intro f g hfg
    exact LinearMap.ext fun x => by
      rw [endℤ_acts_by_evalAtOne f x, endℤ_acts_by_evalAtOne g x, hfg]
  · intro x
    exact ⟨x • LinearMap.id, by simp [evalAtOneℤ]⟩
def degreeRingHomOfIso (M : ModuleCat.{0} ℤ) (e : M ≅ ModuleCat.of ℤ ℤ) :
    End M →+* ℤ :=
  evalAtOneℤ.comp <|
    ((LinearEquiv.conjRingEquiv e.toLinearEquiv).toRingHom).comp
      (ModuleCat.endRingEquiv M).toRingHom
def degreeRingEquivOfIso (M : ModuleCat.{0} ℤ) (e : M ≅ ModuleCat.of ℤ ℤ) :
    End M ≃+* ℤ :=
  ((ModuleCat.endRingEquiv M).trans (LinearEquiv.conjRingEquiv e.toLinearEquiv)).trans
    (RingEquiv.ofBijective evalAtOneℤ evalAtOneℤ_bijective)
def degreeOfIso {n : ℕ}
    (e : (singularHomologyℤ n).obj (TopCat.sphere.{0} n) ≅ ModuleCat.of ℤ ℤ)
    (f : C(Sphere n, Sphere n)) : ℤ :=
  degreeRingHomOfIso _ e (inducedOnTopHomology f)
end SphereOddDegree


