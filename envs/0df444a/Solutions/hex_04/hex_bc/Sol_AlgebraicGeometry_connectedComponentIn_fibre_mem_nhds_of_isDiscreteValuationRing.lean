-- Prove2me | solution 1 for AlgebraicGeometry.connectedComponentIn_fibre_mem_nhds_of_isDiscreteValuationRing
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:43:49.787055+00:00
-- url     : https://prove2.me/submissions/85da0b8e-0276-4285-83d6-eb5ea713d20d

import Mathlib
import Theorems.hex_b5.hex_76.Thm_AlgebraicGeometry_isConnected_preimage_generic_of_flat_of_isReduced
import Theorems.hex_9a.hex_07.Thm_Algebra_Smooth_isReduced_of_field
import Theorems.hex_47.hex_2a.Thm_GlobalTheory_ConnOpen_isOpen_connectedComponent_noetherian

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `AlgebraicGeometry.connectedComponentIn_fibre_mem_nhds_of_isDiscreteValuationRing`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry

private lemma q16od_hred {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] (ϖ : R)
    (hϖ : Irreducible ϖ) {Z : Scheme.{0}} (g : Z ⟶ Spec (.of R)) [Smooth g] (W : Z.Opens)
    (hW : IsAffineOpen W) :
    _root_.IsReduced (Γ(Z, W) ⧸ Ideal.span {Z.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op
      (g.appTop ((Scheme.ΓSpecIso (.of R)).inv ϖ))}) := by
  have hsm : (g.appLE ⊤ W le_top).hom.Smooth :=
    HasRingHomProperty.appLE @Smooth g inferInstance ⟨⊤, isAffineOpen_top _⟩ ⟨W, hW⟩ le_top
  have hiso : ((Scheme.ΓSpecIso (.of R)).inv.hom).Smooth :=
    RingHom.Smooth.of_bijective (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).inv)
  let ψ : R →+* Γ(Z, W) := (g.appLE ⊤ W le_top).hom.comp (Scheme.ΓSpecIso (.of R)).inv.hom
  have hψ : ψ.Smooth := RingHom.Smooth.comp hiso hsm
  let _ := ψ.toAlgebra
  have : Algebra.Smooth R Γ(Z, W) := hψ
  have hmax : (Ideal.span {ϖ} : Ideal R).IsMaximal := by
    rw [← (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ]
    exact IsLocalRing.maximalIdeal.isMaximal R
  let _ : Field (R ⧸ Ideal.span {ϖ}) := Ideal.Quotient.field _
  have := Algebra.Smooth.baseChange R Γ(Z, W) (R ⧸ Ideal.span {ϖ})
  have hred0 : _root_.IsReduced (TensorProduct R (R ⧸ Ideal.span {ϖ}) Γ(Z, W)) :=
    Algebra.Smooth.isReduced_of_field (R ⧸ Ideal.span {ϖ}) _
  have hspan : Ideal.span {Z.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op
      (g.appTop ((Scheme.ΓSpecIso (.of R)).inv ϖ))} =
      Ideal.map (algebraMap R Γ(Z, W)) (Ideal.span {ϖ}) := by
    rw [Ideal.map_span, Set.image_singleton]
    rfl
  rw [hspan]
  exact isReduced_of_injective
    ((Algebra.TensorProduct.quotIdealMapEquivTensorQuot Γ(Z, W) (Ideal.span {ϖ})).toRingEquiv.trans
      (Algebra.TensorProduct.comm R Γ(Z, W) (R ⧸ Ideal.span {ϖ})).toRingEquiv).toRingHom
    (RingEquiv.injective _)

/-- $X^0$ is a neighbourhood of its closed fibre over a discrete valuation ring -/
theorem _root_.solution
    {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {X : Scheme.{0}} (f : X ⟶ Spec (.of R)) [Smooth f] [IsNoetherian X]
    (σ : Spec (.of R) ⟶ X) (hσ : σ ≫ f = 𝟙 _) (x : X) (hx : f x = IsLocalRing.closedPoint R)
    (hx0 : x ∈ connectedComponentIn (f ⁻¹' {f x}) (σ (f x))) :
    {z : X | z ∈ connectedComponentIn (f ⁻¹' {f z}) (σ (f z))} ∈ nhds x := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R

  have hpts : ∀ p : PrimeSpectrum R,
      p = (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R) ∨ p = IsLocalRing.closedPoint R := by
    intro p
    by_cases hp : p.asIdeal = ⊥
    · exact Or.inl (PrimeSpectrum.ext hp)
    · exact Or.inr (PrimeSpectrum.ext (IsLocalRing.eq_maximalIdeal (p.isPrime.isMaximal hp)))
  have hηs : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R) ≠ IsLocalRing.closedPoint R := by
    intro h
    have h1 : ϖ ∈ (IsLocalRing.closedPoint R).asIdeal :=
      (IsLocalRing.mem_maximalIdeal _).mpr hϖ.not_isUnit
    rw [← h] at h1
    exact hϖ.ne_zero h1
  have hηsp : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R) ⤳ IsLocalRing.closedPoint R :=
    (PrimeSpectrum.le_iff_specializes _ _).mp
      (show (⊥ : Ideal R) ≤ (IsLocalRing.closedPoint R).asIdeal from bot_le)
  have hfσ : ∀ p, f (σ p) = p := fun p => by rw [← Scheme.Hom.comp_apply, hσ]; rfl
  rw [hx] at hx0

  have hFs : IsClosed (f ⁻¹' {IsLocalRing.closedPoint R}) :=
    (IsLocalRing.isClosed_singleton_closedPoint R).preimage f.continuous
  have hσs : σ (IsLocalRing.closedPoint R) ∈ f ⁻¹' {IsLocalRing.closedPoint R} := hfσ _
  obtain ⟨O, hO, hOeq⟩ : ∃ O : Set X, IsOpen O ∧ O ∩ f ⁻¹' {IsLocalRing.closedPoint R} =
      connectedComponentIn (f ⁻¹' {IsLocalRing.closedPoint R}) (σ (IsLocalRing.closedPoint R)) := by
    obtain ⟨O, hO, hOeq⟩ := isOpen_induced_iff.mp
      (GlobalTheory.ConnOpen.isOpen_connectedComponent_noetherian (⟨_, hσs⟩ :
        ↥(f ⁻¹' {IsLocalRing.closedPoint R})))
    refine ⟨O, hO, ?_⟩
    rw [connectedComponentIn_eq_image hσs, ← hOeq]
    ext z
    constructor
    · rintro ⟨hzO, hzF⟩
      exact ⟨⟨z, hzF⟩, hzO, rfl⟩
    · rintro ⟨⟨z, hz⟩, hzO, rfl⟩
      exact ⟨hzO, hz⟩

  have hU : IsOpen (f ⁻¹' {IsLocalRing.closedPoint R} ∩ Oᶜ)ᶜ :=
    (hFs.inter hO.isClosed_compl).isOpen_compl
  have hUFs : ∀ z ∈ f ⁻¹' {IsLocalRing.closedPoint R},
      z ∈ (f ⁻¹' {IsLocalRing.closedPoint R} ∩ Oᶜ)ᶜ ↔
        z ∈ connectedComponentIn (f ⁻¹' {IsLocalRing.closedPoint R})
          (σ (IsLocalRing.closedPoint R)) := by
    intro z hz
    rw [← hOeq]
    constructor
    · intro h
      by_contra hc
      exact h ⟨hz, fun hzO => hc ⟨hzO, hz⟩⟩
    · rintro ⟨hzO, -⟩ ⟨-, hc⟩
      exact hc hzO
  have hσsU : σ (IsLocalRing.closedPoint R) ∈ (f ⁻¹' {IsLocalRing.closedPoint R} ∩ Oᶜ)ᶜ :=
    (hUFs _ hσs).mpr (mem_connectedComponentIn hσs)

  have hX1open : IsOpen (connectedComponentIn (f ⁻¹' {IsLocalRing.closedPoint R} ∩ Oᶜ)ᶜ
      (σ (IsLocalRing.closedPoint R))) := by
    rw [connectedComponentIn_eq_image hσsU]
    exact hU.isOpenMap_subtype_val _
      (GlobalTheory.ConnOpen.isOpen_connectedComponent_noetherian _)
  have hC0X1 : connectedComponentIn (f ⁻¹' {IsLocalRing.closedPoint R})
      (σ (IsLocalRing.closedPoint R)) ⊆ connectedComponentIn (f ⁻¹' {IsLocalRing.closedPoint R} ∩ Oᶜ)ᶜ
      (σ (IsLocalRing.closedPoint R)) :=
    isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hσs)
      (fun z hz => (hUFs z (connectedComponentIn_subset _ _ hz)).mpr hz)

  refine Filter.mem_of_superset (hX1open.mem_nhds (hC0X1 hx0)) ?_
  intro z hz
  show z ∈ connectedComponentIn (f ⁻¹' {f z}) (σ (f z))
  rcases hpts (f z) with hfz | hfz
  ·
    let V : X.Opens := ⟨_, hX1open⟩
    have hconnV : ConnectedSpace V :=
      isConnected_iff_connectedSpace.mp (isConnected_connectedComponentIn_iff.mpr hσsU)
    have hconn := AlgebraicGeometry.isConnected_preimage_generic_of_flat_of_isReduced ϖ hϖ
      (V.ι ≫ f) (fun W hW => q16od_hred ϖ hϖ (V.ι ≫ f) W hW)
    have hconnX := hconn.image _ V.ι.continuous.continuousOn
    have hση : σ ⟨⊥, Ideal.isPrime_bot⟩ ∈ (V : Set X) :=
      (hηsp.map σ.continuous).mem_open hX1open (mem_connectedComponentIn hσsU)
    have hsub : V.ι '' ((V.ι ≫ f) ⁻¹' {(⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R)}) ⊆
        connectedComponentIn (f ⁻¹' {(⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R)})
          (σ ⟨⊥, Ideal.isPrime_bot⟩) := by
      refine hconnX.isPreconnected.subset_connectedComponentIn ⟨⟨_, hση⟩, ?_, rfl⟩ ?_
      · show f (σ ⟨⊥, Ideal.isPrime_bot⟩) = _
        exact hfσ _
      · rintro _ ⟨w, hw, rfl⟩
        exact hw
    rw [hfz]
    exact hsub ⟨⟨z, hz⟩, hfz, rfl⟩
  ·
    have hzU : z ∈ (f ⁻¹' {IsLocalRing.closedPoint R} ∩ Oᶜ)ᶜ := connectedComponentIn_subset _ _ hz
    rw [hfz]
    exact (hUFs z hfz).mp hzU

end
