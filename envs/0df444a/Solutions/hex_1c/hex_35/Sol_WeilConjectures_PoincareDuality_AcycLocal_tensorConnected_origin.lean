-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.AcycLocal.tensorConnected_origin
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:53:07.045979+00:00
-- url     : https://prove2.me/submissions/f4fcbbb0-537a-47ff-b616-c282fe4b8f35

import Mathlib
import Definitions.hex_61.hex_57.Def_WeilConjectures_Etale_HenselianFiniteIdem
import Theorems.hex_83.hex_58.Thm_WeilConjectures_Etale_HenselPair_exists_root_of_finite
import Theorems.hex_65.hex_60.Thm_WeilConjectures_PoincareDuality_AcycLocal_isDomain_tHens
import Theorems.hex_39.hex_01.Thm_WeilConjectures_PoincareDuality_AcycLocal_tBase_flat
import Theorems.hex_f4.hex_af.Thm_WeilConjectures_PoincareDuality_AcycLocal_tHens_baseChange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.AcycLocal.tensorConnected_origin`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open Polynomial IsLocalRing TensorProduct

namespace WeilConjectures.Etale.HenselPair

universe u v w

section Root

variable {A : Type u} [CommRing A] [HenselianLocalRing A] {B : Type v} [CommRing B] [Algebra A B]
  [Module.Finite A B]

theorem henselianRing_of_finite : HenselianRing B ((maximalIdeal A).map (algebraMap A B)) where
  jac := map_maximalIdeal_le_jacobson
  is_henselian f hf a₀ h₁ h₂ := exists_root_of_finite f hf a₀ h₁ h₂

end Root

end WeilConjectures.Etale.HenselPair
end

end

section

noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false

open Polynomial IsLocalRing CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace WeilConjectures.PoincareDuality.AcycLocal

open WeilConjectures.Etale.Henselization WeilConjectures.Etale

/-- Connectedness of the fibre at the origin of the affine line -/
theorem _root_.solution (A : Type) [CommRing A] [IsNoetherianRing A] [HenselianLocalRing A]
    {K : Type} [Field K] (φ : A →+* K) (hφ : IsAlgOver φ) :
    TensorConnected (tBase A (maximalIdeal A)) φ := by
  classical
  letI := (tBase A (maximalIdeal A)).toAlgebra
  letI := φ.toAlgebra
  haveI : Module.Flat A (THens A (maximalIdeal A)) := tBase_flat A _
  intro e he
  obtain ⟨S, rfl⟩ := TensorProduct.exists_finset e
  choose c hc hint using hφ
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : A, c₀ = ∏ i ∈ S, c i.2 := ⟨_, rfl⟩
  have hc₀ne : φ c₀ ≠ 0 := by
    rw [hc₀, map_prod]; exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hc i.2
  let F : Set K := ↑(S.image fun i ↦ φ (c i.2) * i.2)
  let B : Subalgebra A K := Algebra.adjoin A F
  haveI : Module.Finite A B := Algebra.finite_adjoin_of_finite_of_isIntegral
    (Finset.finite_toSet _) (by
      intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      exact hint i.2)
  haveI : IsNoetherianRing B := IsNoetherianRing.of_finite A B
  haveI : HenselianRing B ((maximalIdeal A).map (algebraMap A B)) :=
    WeilConjectures.Etale.HenselPair.henselianRing_of_finite
  obtain ⟨ψ⟩ := tHens_baseChange A (maximalIdeal A) B
  haveI : IsDomain (THens B ((maximalIdeal A).map (algebraMap A B))) := isDomain_tHens _ _
  haveI : IsDomain (THens A (maximalIdeal A) ⊗[A] B) := Function.Injective.isDomain ψ ψ.injective

  let j : THens A (maximalIdeal A) ⊗[A] B →ₐ[A] THens A (maximalIdeal A) ⊗[A] K :=
    Algebra.TensorProduct.map (AlgHom.id A _) B.val
  have hj : Function.Injective j := by
    have hjl : ⇑j = ⇑(B.val.toLinearMap.lTensor (THens A (maximalIdeal A))) := by
      funext x
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul h b => simp [j]
      | add x y hx hy => rw [map_add, map_add, hx, hy]
    rw [hjl]
    exact Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective

  have hmem : ∀ i ∈ S, φ c₀ * i.2 ∈ B := by
    intro i hi
    have h1 : φ (c i.2) * i.2 ∈ B :=
      Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, hi, rfl⟩))
    have hpe := Finset.mul_prod_erase S (fun j ↦ c j.2) hi
    have h2 : φ c₀ * i.2 = algebraMap A K (∏ j ∈ S.erase i, c j.2) * (φ (c i.2) * i.2) := by
      rw [hc₀, ← hpe, map_mul]; change _ = φ _ * _; ring
    rw [h2]; exact B.mul_mem (B.algebraMap_mem _) h1
  let y : THens A (maximalIdeal A) ⊗[A] B :=
    ∑ i ∈ S.attach, i.1.1 ⊗ₜ ⟨φ c₀ * i.1.2, hmem i.1 i.2⟩
  set a := algebraMap A (THens A (maximalIdeal A) ⊗[A] K) c₀ with ha_def
  have hy : j y = a * ∑ i ∈ S, i.1 ⊗ₜ[A] i.2 := by
    rw [Finset.mul_sum, ← Finset.sum_attach S (fun i ↦ a * (i.1 ⊗ₜ[A] i.2)), map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ha_def, Algebra.TensorProduct.algebraMap_apply', Algebra.TensorProduct.tmul_mul_tmul,
      one_mul]
    rfl
  have ha : IsUnit a := by
    rw [ha_def, Algebra.TensorProduct.algebraMap_apply', ← Algebra.TensorProduct.includeRight_apply]
    exact (IsUnit.mk0 _ hc₀ne).map _
  set e := ∑ i ∈ S, i.1 ⊗ₜ[A] i.2 with he_def
  have key : j (y * y) = j (algebraMap A _ c₀ * y) := by
    rw [map_mul, map_mul, AlgHom.commutes, hy, ← ha_def]
    calc a * e * (a * e) = a * (a * (e * e)) := by ring
      _ = a * (a * e) := by rw [he.eq]
  have hyy : y * (y - algebraMap A _ c₀) = 0 := by
    have := hj key
    rw [mul_sub, this, mul_comm y, sub_self]
  rcases mul_eq_zero.mp hyy with h0 | h1
  · left
    have : a * e = 0 := by rw [← hy, h0, map_zero]
    exact ha.mul_right_eq_zero.mp this
  · right
    have h1' : y = algebraMap A _ c₀ := sub_eq_zero.mp h1
    have : a * e = a * 1 := by rw [← hy, h1', AlgHom.commutes, mul_one]
    exact ha.mul_left_cancel this

end WeilConjectures.PoincareDuality.AcycLocal
end

end
