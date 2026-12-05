-- Prove2me | solution 1 for WeilConjectures.Etale.subsingleton_H_tensor_of_isPurelyInseparable
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:09:44.18221+00:00
-- url     : https://prove2.me/submissions/ae7c818b-8c4e-44ce-a5d9-196204aa27bd

import Mathlib
import Theorems.hex_a0.hex_ed.Thm_WeilConjectures_Etale_bijective_pullbackH_of_universalHomeo
import Theorems.hex_28.hex_17.Thm_WeilConjectures_Etale_injective_tensor_map_of_field
import Theorems.hex_d8.hex_8e.Thm_WeilConjectures_Etale_universalHomeo_specMap_of_pow

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.subsingleton_H_tensor_of_isPurelyInseparable`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale TensorProduct
open WeilConjectures.Etale

namespace WeilConjectures.Etale

/-- Étale cohomology is unchanged by a purely inseparable extension -/
theorem _root_.solution (R B Ks K : Type) [CommRing R] [CommRing B]
    [Field Ks] [Field K] [Algebra R B] [Algebra R Ks] [Algebra R K] [Algebra Ks K]
    [IsScalarTower R Ks K] [IsPurelyInseparable Ks K] (Λ : Ab.{1}) (v : ℕ)
    (h : Subsingleton (SmallEtaleCohomology (Spec (.of (B ⊗[R] Ks)))
      (const (Spec (.of (B ⊗[R] Ks))) Λ) v)) :
    Subsingleton (SmallEtaleCohomology (Spec (.of (B ⊗[R] K)))
      (const (Spec (.of (B ⊗[R] K))) Λ) v) := by
  obtain ⟨q, hq⟩ := ExpChar.exists Ks
  have hq0 : 0 < q := Nat.pos_of_ne_zero (expChar_ne_zero Ks q)
  have hqK : ExpChar K q := expChar_of_injective_algebraMap (algebraMap Ks K).injective q
  let f : B ⊗[R] Ks →ₐ[R] B ⊗[R] K :=
    Algebra.TensorProduct.map (AlgHom.id R B) (IsScalarTower.toAlgHom R Ks K)
  let β : CommRingCat.of (B ⊗[R] Ks) ⟶ CommRingCat.of (B ⊗[R] K) :=
    CommRingCat.ofHom f.toRingHom
  have hinj : Function.Injective β.hom := injective_tensor_map_of_field R B Ks K
  have hpow : ∀ z : B ⊗[R] K, ∃ m, z ^ q ^ m ∈ β.hom.range := by
    intro z
    rcases subsingleton_or_nontrivial (B ⊗[R] K) with hs | hs
    · exact ⟨0, ⟨0, Subsingleton.elim _ _⟩⟩
    have : ExpChar (B ⊗[R] K) q :=
      expChar_of_injective_ringHom
        (Algebra.TensorProduct.includeRight : K →ₐ[R] B ⊗[R] K).toRingHom.injective q
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, ⟨0, by simp⟩⟩
    | tmul b k =>
      obtain ⟨m, y, hy⟩ := IsPurelyInseparable.pow_mem Ks q k
      refine ⟨m, ((b ^ q ^ m) ⊗ₜ[R] y : B ⊗[R] Ks), ?_⟩
      change f ((b ^ q ^ m) ⊗ₜ[R] y) = _
      rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.tmul_pow]
      simp only [AlgHom.coe_id, id_eq, IsScalarTower.coe_toAlgHom']
      rw [hy]
    | add x y hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      refine ⟨a + b, ?_⟩
      rw [add_pow_expChar_pow]
      refine add_mem ?_ ?_
      · rw [pow_add, pow_mul]
        exact pow_mem ha _
      · rw [pow_add, mul_comm, pow_mul]
        exact pow_mem hb _
  have hfrob : ∀ (L : Type) [Field L] (_ : CommRingCat.of (B ⊗[R] Ks) →+* L) (m : ℕ),
      Function.Injective (fun x : L ↦ x ^ q ^ m) := by
    intro L _ g m
    have : ExpChar L q := expChar_of_injective_ringHom
      (g.comp (Algebra.TensorProduct.includeRight : Ks →ₐ[R] B ⊗[R] Ks).toRingHom).injective q
    have := iterateFrobenius_inj L q m
    exact fun a b hab ↦ this (by simpa [iterateFrobenius_def] using hab)
  obtain ⟨hI, hU, hS⟩ := universalHomeo_specMap_of_pow β q hq0 hinj hpow hfrob
  have hb := bijective_pullbackH_of_universalHomeo (Spec.map β) Λ v
  exact ⟨fun x y ↦ hb.2.forall₂.2 (fun _ _ ↦ congrArg _ (Subsingleton.elim _ _)) x y⟩

end WeilConjectures.Etale
end

end
