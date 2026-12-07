-- Prove2me | solution 1 for WeilConjectures.Etale.exists_open_etale_of_isIntegralClosure
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T18:15:45.612947+00:00
-- url     : https://prove2.me/submissions/72dede46-e1af-472a-ab51-055441c44287

import Mathlib
import Theorems.hex_65.hex_60.Thm_WeilConjectures_PoincareDuality_AcycLocal_isDomain_tHens
import Theorems.hex_39.hex_01.Thm_WeilConjectures_PoincareDuality_AcycLocal_tBase_flat
import Theorems.hex_49.hex_37.Thm_WeilConjectures_PoincareDuality_AcycLocal_tHens_baseChange_spec
import Theorems.hex_be.hex_ce.Thm_WeilConjectures_Etale_algebraMapSubmonoid_map_map
import Theorems.hex_58.hex_be.Thm_WeilConjectures_Etale_exists_open_codim_two_etale
import Theorems.hex_fd.hex_47.Thm_WeilConjectures_Etale_integralClosure_finite_of_finite_etale
import Theorems.hex_33.hex_46.Thm_WeilConjectures_Etale_isEtaleAt_integralClosure_of_uniformizer
import Theorems.hex_e6.hex_92.Thm_WeilConjectures_Etale_isEtaleAt_integralClosure_tensor_of_not_mem
import Theorems.hex_4e.hex_09.Thm_WeilConjectures_Etale_tensor_finite_etale_localization

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_open_etale_of_isIntegralClosure`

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

/-- The normalization after a Kummer extension is étale off codimension two (given the data) -/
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
    (F₂ : Type) [Field F₂] [Algebra F F₂] [Algebra A F₂] [IsScalarTower A F F₂]
    [FiniteDimensional F F₂] [Algebra.IsSeparable F F₂] {κ : Type} [Finite κ] (a : κ → A)
    (w : κ → F₂) (hw : ∀ k, w k ^ Module.finrank K L = algebraMap A F₂ (a k))
    (hgen : Algebra.adjoin F (Set.range w) = ⊤)
    (A₂ : Type) [CommRing A₂] [IsDomain A₂] [Algebra A A₂] [Algebra A₂ F₂]
    [IsScalarTower A A₂ F₂] [IsIntegralClosure A₂ A F₂]
    (f : A) (hf0 : f ≠ 0)
    [Module.Finite (THens A (maximalIdeal A)) (integralClosure (THens A (maximalIdeal A)) E)]
    (hfE : ∀ (P : Ideal (integralClosure (THens A (maximalIdeal A)) E)) [P.IsPrime],
      algebraMap (THens A (maximalIdeal A)) (integralClosure (THens A (maximalIdeal A)) E)
        (tBase A (maximalIdeal A) f) ∉ P → Algebra.IsEtaleAt (THens A (maximalIdeal A)) P)
    (hloc : ∀ (p : Ideal A) [p.IsPrime], p.height = 1 → f ∈ p → ∃ (π : A) (k₀ : κ), π ∈ p ∧
      π ≠ 0 ∧ (∀ x ∈ p, ∃ t, t ∉ p ∧ t * x ∈ Ideal.span {π}) ∧ a k₀ = π ∧
      ∀ k, k ≠ k₀ → a k ∉ p) :
    letI : Algebra A (THens A (maximalIdeal A)) := (tBase A (maximalIdeal A)).toAlgebra
    IsDomain (THens A (maximalIdeal A) ⊗[A] A₂) →
    IsNoetherianRing (THens A (maximalIdeal A) ⊗[A] A₂) →
    IsIntegrallyClosed (THens A (maximalIdeal A) ⊗[A] A₂) →
    Module.Finite (THens A (maximalIdeal A) ⊗[A] A₂)
      (integralClosure (THens A (maximalIdeal A) ⊗[A] A₂)
        ((THens A (maximalIdeal A) ⊗[A] A₂) ⊗[THens A (maximalIdeal A)] E)) ∧
    ∃ V : TopologicalSpace.Opens (PrimeSpectrum A₂), PrimeSpectrum.ComplementCodimAtLeastTwo V ∧
      ∀ (Q : Ideal (integralClosure (THens A (maximalIdeal A) ⊗[A] A₂)
          ((THens A (maximalIdeal A) ⊗[A] A₂) ⊗[THens A (maximalIdeal A)] E))) [Q.IsPrime],
        (⟨Q.comap ((algebraMap (THens A (maximalIdeal A) ⊗[A] A₂)
            (integralClosure (THens A (maximalIdeal A) ⊗[A] A₂)
              ((THens A (maximalIdeal A) ⊗[A] A₂) ⊗[THens A (maximalIdeal A)] E))).comp
            (Algebra.TensorProduct.includeRight (R := A) (A := THens A (maximalIdeal A))
              (B := A₂)).toRingHom), Ideal.comap_isPrime _ Q⟩ : PrimeSpectrum A₂) ∈ V →
        Algebra.IsEtaleAt (THens A (maximalIdeal A) ⊗[A] A₂) Q := by
  classical
  letI : Algebra A (THens A (maximalIdeal A)) := (tBase A (maximalIdeal A)).toAlgebra
  intro hdom hnoeth hnorm
  set H := THens A (maximalIdeal A)
  haveI := hdom
  haveI := hnoeth
  haveI := hnorm
  haveI : IsDomain H := isDomain_tHens A (maximalIdeal A)
  haveI : Module.Flat A H := tBase_flat A (maximalIdeal A)
  haveI : FaithfulSMul A H := Module.isTorsionFree_iff_faithfulSMul.mp inferInstance
  haveI : IsLocalization (Algebra.algebraMapSubmonoid H A⁰) BF := ‹_›

  have hg : ∀ (p : Ideal A) [p.IsPrime], p.height = 1 → f ∈ p →
      ∀ (Q : Ideal (integralClosure (H ⊗[A] A₂) ((H ⊗[A] A₂) ⊗[H] E))) [Q.IsPrime],
        Disjoint (Q : Set (integralClosure (H ⊗[A] A₂) ((H ⊗[A] A₂) ⊗[H] E)))
          (Algebra.algebraMapSubmonoid (integralClosure (H ⊗[A] A₂) ((H ⊗[A] A₂) ⊗[H] E))
            ((p.primeCompl.map (tBase A (maximalIdeal A))).map (algebraMap H (H ⊗[A] A₂))) :
              Set _) →
        Algebra.IsEtaleAt (H ⊗[A] A₂) Q := fun p _ hp1 hfp ↦ by
    obtain ⟨π, k₀, hπp, hπ0, hπ, ha₀, ha⟩ := hloc p hp1 hfp
    exact isEtaleAt_integralClosure_of_uniformizer A F BF E K L hm F₂ a w hw hgen A₂ p π hπp
      hπ0 hπ k₀ ha₀ ha

  haveI : Module.Finite A A₂ := IsIntegralClosure.finite A F F₂ A₂
  have hinjA : Function.Injective (algebraMap A A₂) := by
    intro x y hxy
    have h := congrArg (algebraMap A₂ F₂) hxy
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply A F F₂, IsScalarTower.algebraMap_apply A F F₂] at h
    exact IsFractionRing.injective A F ((algebraMap F F₂).injective h)
  haveI : FaithfulSMul A A₂ := (faithfulSMul_iff_algebraMap_injective A A₂).mpr hinjA

  letI : Algebra A₂ (H ⊗[A] A₂) := Algebra.TensorProduct.rightAlgebra
  obtain ⟨e, he⟩ := tHens_baseChange_spec A (maximalIdeal A) A₂
  haveI : Nontrivial (THens A₂ ((maximalIdeal A).map (algebraMap A A₂))) :=
    e.symm.toRingHom.domain_nontrivial
  letI := (tBase A₂ ((maximalIdeal A).map (algebraMap A A₂))).toAlgebra
  haveI : Module.Flat A₂ (THens A₂ ((maximalIdeal A).map (algebraMap A A₂))) :=
    tBase_flat A₂ ((maximalIdeal A).map (algebraMap A A₂))
  have hinjR : Function.Injective (algebraMap A₂ (H ⊗[A] A₂)) := by
    intro x y hxy
    apply FaithfulSMul.algebraMap_injective A₂ (THens A₂ ((maximalIdeal A).map (algebraMap A A₂)))
    change tBase _ _ x = tBase _ _ y
    rw [← he, ← he]
    exact congrArg e hxy
  have hAB₂ : ∀ x : A, algebraMap A (H ⊗[A] A₂) x = algebraMap A₂ (H ⊗[A] A₂) (algebraMap A A₂ x) :=
    fun x ↦ by
      change algebraMap A H x ⊗ₜ[A] (1 : A₂) = (1 : H) ⊗ₜ[A] algebraMap A A₂ x
      rw [Algebra.algebraMap_eq_smul_one (A := H), Algebra.algebraMap_eq_smul_one (A := A₂),
        TensorProduct.smul_tmul]
  haveI : FaithfulSMul A (H ⊗[A] A₂) := by
    rw [faithfulSMul_iff_algebraMap_injective]
    intro x y hxy
    rw [hAB₂, hAB₂] at hxy
    exact hinjA (hinjR hxy)

  obtain ⟨_, _, hYfin, hYet, hYloc⟩ := tensor_finite_etale_localization H (H ⊗[A] A₂) BF E
    (A⁰.map (tBase A (maximalIdeal A)))
  have hsub : Algebra.algebraMapSubmonoid (H ⊗[A] A₂) (A⁰.map (tBase A (maximalIdeal A))) =
      Algebra.algebraMapSubmonoid (H ⊗[A] A₂) A⁰ := by
    ext x
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨a, ha, (IsScalarTower.algebraMap_apply A H (H ⊗[A] A₂) a).symm⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨_, ⟨a, ha, rfl⟩, (IsScalarTower.algebraMap_apply A H (H ⊗[A] A₂) a).symm⟩
  haveI : IsLocalization (Algebra.algebraMapSubmonoid (H ⊗[A] A₂) A⁰)
      ((H ⊗[A] A₂) ⊗[H] BF) := hsub ▸ hYloc
  haveI := hYfin
  haveI := hYet
  have hCfin := integralClosure_finite_of_finite_etale A (H ⊗[A] A₂) ((H ⊗[A] A₂) ⊗[H] BF)
    ((H ⊗[A] A₂) ⊗[H] E)
  refine ⟨hCfin, ?_⟩

  haveI : Algebra.FinitePresentation (H ⊗[A] A₂)
      (integralClosure (H ⊗[A] A₂) ((H ⊗[A] A₂) ⊗[H] E)) :=
    (Algebra.FinitePresentation.of_finiteType (R := H ⊗[A] A₂)
      (A := integralClosure (H ⊗[A] A₂) ((H ⊗[A] A₂) ⊗[H] E))).mp inferInstance
  letI : Algebra A₂ (integralClosure (H ⊗[A] A₂) ((H ⊗[A] A₂) ⊗[H] E)) :=
    ((algebraMap (H ⊗[A] A₂) (integralClosure (H ⊗[A] A₂) ((H ⊗[A] A₂) ⊗[H] E))).comp
      (algebraMap A₂ (H ⊗[A] A₂))).toAlgebra
  haveI : IsScalarTower A₂ (H ⊗[A] A₂) (integralClosure (H ⊗[A] A₂) ((H ⊗[A] A₂) ⊗[H] E)) :=
    IsScalarTower.of_algebraMap_eq' rfl
  letI : Algebra A (integralClosure (H ⊗[A] A₂) ((H ⊗[A] A₂) ⊗[H] E)) :=
    ((algebraMap (H ⊗[A] A₂) (integralClosure (H ⊗[A] A₂) ((H ⊗[A] A₂) ⊗[H] E))).comp
      (algebraMap A (H ⊗[A] A₂))).toAlgebra
  haveI : IsScalarTower A A₂ (integralClosure (H ⊗[A] A₂) ((H ⊗[A] A₂) ⊗[H] E)) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ by
      change algebraMap (H ⊗[A] A₂) _ (algebraMap A (H ⊗[A] A₂) x) =
        algebraMap (H ⊗[A] A₂) _ (algebraMap A₂ (H ⊗[A] A₂) (algebraMap A A₂ x))
      rw [hAB₂]
  obtain ⟨V, hV, hVet⟩ := exists_open_codim_two_etale A A₂ (H ⊗[A] A₂)
    (integralClosure (H ⊗[A] A₂) ((H ⊗[A] A₂) ⊗[H] E)) f hf0
    (fun Q _ hQ ↦ isEtaleAt_integralClosure_tensor_of_not_mem A H BF E (H ⊗[A] A₂) f hf0 hfE Q hQ)
    (fun p _ hp1 hfp Q _ hQ ↦ hg p hp1 hfp Q (by
      rw [algebraMapSubmonoid_map_map (H := H) (B₂ := H ⊗[A] A₂)
        (C := integralClosure (H ⊗[A] A₂) ((H ⊗[A] A₂) ⊗[H] E))
        (tBase A (maximalIdeal A)) (algebraMap A (H ⊗[A] A₂))
        (fun a ↦ (IsScalarTower.algebraMap_apply A H (H ⊗[A] A₂) a).symm)]
      exact hQ))
  exact ⟨V, hV, fun Q _ hQV ↦ hVet Q hQV⟩

end WeilConjectures.Etale
end

end
