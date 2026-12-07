-- Prove2me | solution 1 for WeilConjectures.Etale.isEtaleAt_integralClosure_of_uniformizer
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T18:11:19.639313+00:00
-- url     : https://prove2.me/submissions/3ee15353-3a95-41c5-ae33-62beb6fadfa2

import Mathlib
import Theorems.hex_65.hex_60.Thm_WeilConjectures_PoincareDuality_AcycLocal_isDomain_tHens
import Theorems.hex_39.hex_01.Thm_WeilConjectures_PoincareDuality_AcycLocal_tBase_flat
import Theorems.hex_17.hex_d0.Thm_WeilConjectures_Etale_exists_isLocalization_away_of_isDVR
import Theorems.hex_5e.hex_fb.Thm_WeilConjectures_Etale_exists_localization_etale_over_kummer
import Theorems.hex_b8.hex_4c.Thm_WeilConjectures_Etale_isEtaleAt_integralClosure_tensor_of_kummer

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.isEtaleAt_integralClosure_of_uniformizer`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open private WeilConjectures.Etale.etaleProperty WeilConjectures.Etale.etale_right_of_comp from Definitions.hex_23.hex_a2.Def_FiniteFields_Etale_AlgebraicHenselization

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace WeilConjectures.Etale
open private etaleProperty etale_right_of_comp from Definitions.hex_23.hex_a2.Def_FiniteFields_Etale_AlgebraicHenselization

universe u

private instance instSolutionAux1 : etaleProperty.IsStableUnderComposition where
  comp_mem f g hf hg := RingHom.Etale.stableUnderComposition f.hom g.hom hf hg

private instance instSolutionAux2 : etaleProperty.IsStableUnderCobaseChange :=
  RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.mpr
    RingHom.Etale.isStableUnderBaseChange

private instance instSolutionAux3 : etaleProperty.ContainsIdentities where
  id_mem X := RingHom.Etale.containsIdentities X

private instance instSolutionAux4 : etaleProperty.HasOfPrecompProperty etaleProperty where
  of_precomp f g hf hfg := etale_right_of_comp f.hom g.hom hf hfg

variable {A C : Type u} [CommRing A] [CommRing C]

variable {D : Type u} [CommRing D]

variable {B : Type u} [CommRing B]

end WeilConjectures.Etale
end

end

section

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open Polynomial IsLocalRing
open scoped TensorProduct nonZeroDivisors
open WeilConjectures.PoincareDuality.AcycLocal

namespace WeilConjectures.Etale

/-- The normalization after a Kummer extension is étale above a height one prime -/
theorem _root_.solution
    (A : Type) [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsIntegrallyClosed A]
    [HenselianLocalRing A] (F : Type) [Field F] [Algebra A F] [IsFractionRing A F]
    (BF : Type) [CommRing BF] [Algebra (THens A (maximalIdeal A)) BF]
    [IsLocalization (A⁰.map (tBase A (maximalIdeal A))) BF]
    (E : Type) [CommRing E] [IsDomain E] [Algebra BF E] [Module.Finite BF E] [Algebra.Etale BF E]
    [Algebra (THens A (maximalIdeal A)) E] [IsScalarTower (THens A (maximalIdeal A)) BF E]
    (K L : Type) [Field K] [Field L] [Algebra BF K] [IsFractionRing BF K] [Algebra E L]
    [IsFractionRing E L] [Algebra K L] [Algebra BF L] [IsScalarTower BF K L] [IsScalarTower BF E L]
    [IsGalois K L] [FiniteDimensional K L] (hm : IsUnit ((Module.finrank K L : ℕ) : A))
    (F₂ : Type) [Field F₂] [Algebra F F₂] [Algebra A F₂] [IsScalarTower A F F₂] {κ : Type}
    [Finite κ] (a : κ → A) (w : κ → F₂)
    (hw : ∀ k, w k ^ Module.finrank K L = algebraMap A F₂ (a k))
    (hgen : Algebra.adjoin F (Set.range w) = ⊤)
    (A₂ : Type) [CommRing A₂] [Algebra A A₂] [Algebra A₂ F₂] [IsScalarTower A A₂ F₂]
    [IsIntegralClosure A₂ A F₂]
    (p : Ideal A) [p.IsPrime] (π : A) (hπp : π ∈ p) (hπ0 : π ≠ 0)
    (hπ : ∀ x ∈ p, ∃ t, t ∉ p ∧ t * x ∈ Ideal.span {π}) (k₀ : κ) (ha₀ : a k₀ = π)
    (ha : ∀ k, k ≠ k₀ → a k ∉ p) :
    letI : Algebra A (THens A (maximalIdeal A)) := (tBase A (maximalIdeal A)).toAlgebra
    ∀ (Q : Ideal (integralClosure (THens A (maximalIdeal A) ⊗[A] A₂)
        ((THens A (maximalIdeal A) ⊗[A] A₂) ⊗[THens A (maximalIdeal A)] E))) [Q.IsPrime],
      Disjoint (Q : Set (integralClosure (THens A (maximalIdeal A) ⊗[A] A₂)
        ((THens A (maximalIdeal A) ⊗[A] A₂) ⊗[THens A (maximalIdeal A)] E)))
        (Algebra.algebraMapSubmonoid (integralClosure (THens A (maximalIdeal A) ⊗[A] A₂)
          ((THens A (maximalIdeal A) ⊗[A] A₂) ⊗[THens A (maximalIdeal A)] E))
        ((p.primeCompl.map (tBase A (maximalIdeal A))).map
          (algebraMap (THens A (maximalIdeal A)) (THens A (maximalIdeal A) ⊗[A] A₂))) : Set _) →
      Algebra.IsEtaleAt (THens A (maximalIdeal A) ⊗[A] A₂) Q := by
  classical
  letI : Algebra A (THens A (maximalIdeal A)) := (tBase A (maximalIdeal A)).toAlgebra
  intro Q _ hQ
  set H := THens A (maximalIdeal A)
  set m := Module.finrank K L

  haveI : IsDomain H := isDomain_tHens A (maximalIdeal A)
  haveI : Module.Flat A H := tBase_flat A (maximalIdeal A)
  haveI : FaithfulSMul A H := Module.isTorsionFree_iff_faithfulSMul.mp inferInstance

  set Ap := Localization.AtPrime p
  have hπAp : algebraMap A Ap π ≠ 0 := fun h ↦ hπ0 (IsLocalization.injective Ap
    p.primeCompl_le_nonZeroDivisors (h.trans (map_zero _).symm))
  have hmax : maximalIdeal Ap = Ideal.span {algebraMap A Ap π} := by
    apply le_antisymm
    · intro x hx
      obtain ⟨⟨y, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl x
      have hy : y ∈ p := by
        by_contra hy
        exact hx ((IsLocalization.AtPrime.isUnit_mk'_iff Ap p y s).mpr hy)
      obtain ⟨t, ht, hty⟩ := hπ y hy
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hty
      rw [Ideal.mem_span_singleton']
      refine ⟨IsLocalization.mk' Ap c (⟨t, ht⟩ * s), ?_⟩
      rw [mul_comm, IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_eq_iff_eq]
      congr 1
      simp only [Submonoid.coe_mul]
      linear_combination (s : A) * hc
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff Ap p π).mpr hπp
  have hnf : ¬IsField Ap := by
    rw [isField_iff_maximalIdeal_eq, hmax]
    exact fun h ↦ hπAp (Ideal.span_singleton_eq_bot.mp h)
  haveI : IsDiscreteValuationRing Ap :=
    ((IsDiscreteValuationRing.TFAE Ap hnf).out 4 0).mp
      (⟨⟨algebraMap A Ap π, hmax⟩⟩ : (maximalIdeal Ap).IsPrincipal)
  have hirr : Irreducible (algebraMap A Ap π) :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr hmax

  let R := Localization (p.primeCompl.map (tBase A (maximalIdeal A)))
  haveI : IsLocalization (Algebra.algebraMapSubmonoid H A⁰) BF := ‹_›
  haveI : IsLocalization (p.primeCompl.map (algebraMap A H)) R := Localization.isLocalization
  obtain ⟨_, _, hAway⟩ := exists_isLocalization_away_of_isDVR A p π hirr H R BF

  have hm0 : m ≠ 0 := Module.finrank_pos.ne'
  obtain ⟨T, _, _, _, _, _, _, _, _, hlocT, _⟩ := exists_localization_etale_over_kummer A p π hirr m
    hm0 hm F F₂ a k₀ ha₀ ha w hw hgen R
  let eA : A₂ ≃ₐ[A] integralClosure A F₂ := IsIntegralClosure.equiv A A₂ F₂ (integralClosure A F₂)
  let e : H ⊗[A] integralClosure A F₂ ≃ₐ[H] H ⊗[A] A₂ :=
    Algebra.TensorProduct.congr AlgEquiv.refl eA.symm
  letI : Algebra (H ⊗[A] A₂) T :=
    ((algebraMap (H ⊗[A] integralClosure A F₂) T).comp e.toRingEquiv.symm.toRingHom).toAlgebra
  have hlocT' := IsLocalization.isLocalization_of_base_ringEquiv
    (S := T) ((p.primeCompl.map (tBase A (maximalIdeal A))).map
      (algebraMap H (H ⊗[A] integralClosure A F₂))) e.toRingEquiv
  have hMeq : ((p.primeCompl.map (tBase A (maximalIdeal A))).map
      (algebraMap H (H ⊗[A] integralClosure A F₂))).map e.toRingEquiv =
      (p.primeCompl.map (tBase A (maximalIdeal A))).map (algebraMap H (H ⊗[A] A₂)) := by
    ext x
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨y, hy, (e.commutes y).symm⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨algebraMap H (H ⊗[A] integralClosure A F₂) y, ⟨y, hy, rfl⟩, e.commutes y⟩
  haveI : IsLocalization ((p.primeCompl.map (tBase A (maximalIdeal A))).map
      (algebraMap H (H ⊗[A] A₂))) T := hMeq ▸ hlocT'
  haveI : IsScalarTower H (H ⊗[A] A₂) T := IsScalarTower.of_algebraMap_eq fun h ↦ by
    change algebraMap H T h = algebraMap (H ⊗[A] integralClosure A F₂) T
      (e.symm (algebraMap H (H ⊗[A] A₂) h))
    rw [e.symm.commutes, ← IsScalarTower.algebraMap_apply]

  letI : Algebra R K := ((algebraMap BF K).comp (algebraMap R BF)).toAlgebra
  haveI : IsScalarTower R BF K := IsScalarTower.of_algebraMap_eq' rfl
  letI : Algebra R L := ((algebraMap BF L).comp (algebraMap R BF)).toAlgebra
  haveI : IsScalarTower R BF L := IsScalarTower.of_algebraMap_eq' rfl
  letI : Algebra R E := ((algebraMap BF E).comp (algebraMap R BF)).toAlgebra
  haveI : IsScalarTower R BF E := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsScalarTower R K L := IsScalarTower.of_algebraMap_eq fun r ↦ by
    rw [IsScalarTower.algebraMap_apply R BF L, IsScalarTower.algebraMap_apply BF K L,
      ← IsScalarTower.algebraMap_apply R BF K]
  haveI : IsScalarTower R E L := IsScalarTower.of_algebraMap_eq fun r ↦ by
    rw [IsScalarTower.algebraMap_apply R BF L, IsScalarTower.algebraMap_apply BF E L,
      ← IsScalarTower.algebraMap_apply R BF E]
  haveI : IsScalarTower H R E := IsScalarTower.of_algebraMap_eq fun h ↦ by
    rw [IsScalarTower.algebraMap_apply H BF E, IsScalarTower.algebraMap_apply H R BF,
      ← IsScalarTower.algebraMap_apply R BF E]

  have hA0H : Algebra.algebraMapSubmonoid H A⁰ ≤ H⁰ := by
    rintro _ ⟨a, ha, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero fun h ↦ nonZeroDivisors.ne_zero ha
      (FaithfulSMul.algebraMap_injective A H (h.trans (map_zero _).symm))
  haveI : IsDomain BF := IsLocalization.isDomain_of_le_nonZeroDivisors (S := BF) hA0H
  have hpH : p.primeCompl.map (algebraMap A H) ≤ H⁰ := by
    rintro _ ⟨a, ha, rfl⟩
    exact hA0H ⟨a, p.primeCompl_le_nonZeroDivisors ha, rfl⟩
  haveI : IsDomain R := IsLocalization.isDomain_of_le_nonZeroDivisors (S := R) hpH
  have hπR : algebraMap H R (algebraMap A H π) ≠ 0 := fun h ↦ hπ0
    (FaithfulSMul.algebraMap_injective A H ((IsLocalization.injective R hpH
      (h.trans (map_zero _).symm)).trans (map_zero _).symm))
  have hinjR : Function.Injective (algebraMap R BF) :=
    IsLocalization.injective BF (M := Submonoid.powers (algebraMap H R (algebraMap A H π)))
      (powers_le_nonZeroDivisors_of_noZeroDivisors hπR)
  haveI : IsFractionRing R K := by
    have h1 := IsLocalization.localization_localization_isLocalization_of_has_all_units
      (M := Submonoid.powers (algebraMap H R (algebraMap A H π))) (S := BF) (N := BF⁰) K
      fun x hx ↦ hx.mem_nonZeroDivisors
    have h2 : BF⁰.comap (algebraMap R BF) = R⁰ := by
      ext r
      simp only [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
      exact (map_ne_zero_iff _ hinjR)
    rw [h2] at h1
    exact h1

  let G := L ≃ₐ[K] L
  have hG : Nat.card G = m := IsGalois.card_aut_eq_finrank K L
  exact isEtaleAt_integralClosure_tensor_of_kummer A p π hπ0 hπp hπ m hm R _ rfl _ rfl BF E K L G
    hG (H ⊗[A] A₂) T Q hQ

end WeilConjectures.Etale
end

end
