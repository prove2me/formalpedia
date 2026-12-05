-- Prove2me | solution 1 for WeilConjectures.Etale.exists_etale_polynomial_coordinate_of_smoothOfRelativeDimension_one
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T19:40:26.662557+00:00
-- url     : https://prove2.me/submissions/77af3550-7925-4c26-984b-737d902e57c2

import Mathlib

set_option maxHeartbeats 400000

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_etale_polynomial_coordinate_of_smoothOfRelativeDimension_one`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.Etale

/-- Local étale coordinate for a smooth morphism of relative dimension one over an étale base -/
theorem _root_.solution {U V' S : Scheme.{0}} (g : U ⟶ V') (h : V' ⟶ S) [IsAffine V'] [Smooth g] [Etale h]
    (h1 : SmoothOfRelativeDimension 1 (g ≫ h)) (y : U) :
    ∃ (D : V'.Opens) (_ : IsAffineOpen D) (V : U.Opens) (_ : IsAffineOpen V) (hVle : V ≤ g ⁻¹ᵁ D),
      y ∈ V ∧ Function.Surjective (g.resLE D V hVle) ∧
      ∃ P : Polynomial Γ(V', D) →+* Γ(U, V), P.Etale ∧ P.comp Polynomial.C = (g.appLE D V hVle).hom := by
  classical
  obtain ⟨US, hUS, V₀, hV₀, hyV₀, e₀, hstd⟩ := h1.exists_isStandardSmoothOfRelativeDimension y

  have hOopen : IsOpen ((h ⁻¹ᵁ US : Set V') ∩ g '' (V₀ : Set U)) :=
    (h ⁻¹ᵁ US).isOpen.inter (g.isOpenMap _ V₀.isOpen)
  have hvO : g y ∈ (h ⁻¹ᵁ US : Set V') ∩ g '' (V₀ : Set U) :=
    ⟨e₀ hyV₀, y, hyV₀, rfl⟩
  obtain ⟨_, ⟨_, ⟨r, rfl⟩, rfl⟩, hvr, hrsub⟩ :=
    (isBasis_basicOpen V').exists_subset_of_mem_open hvO hOopen
  let D := V'.basicOpen r
  have hD : IsAffineOpen D := (isAffineOpen_top _).basicOpen r
  have hDle : D ≤ h ⁻¹ᵁ US := fun w hw => (hrsub hw).1

  let s : Γ(U, V₀) := U.presheaf.map (homOfLE le_top).op (g.appTop r)
  let V := U.basicOpen s
  have hV : IsAffineOpen V := hV₀.basicOpen s
  have hVeq : (V : Set U) = (V₀ : Set U) ∩ g ⁻¹' (D : Set V') := by
    show ((U.basicOpen s : U.Opens) : Set U) = _
    rw [Scheme.basicOpen_res, ← Scheme.preimage_basicOpen_top]
    rfl
  have hVmem : ∀ z, z ∈ V ↔ z ∈ V₀ ∧ g z ∈ D := by
    intro z
    have : z ∈ (V : Set U) ↔ z ∈ (V₀ : Set U) ∩ g ⁻¹' (D : Set V') := by rw [hVeq]
    exact this
  have hVle : V ≤ g ⁻¹ᵁ D := fun z hz => ((hVmem z).1 hz).2
  have hVV₀ : V ≤ V₀ := fun z hz => ((hVmem z).1 hz).1
  have hyV : y ∈ V := (hVmem y).2 ⟨hyV₀, hvr⟩
  have eV : V ≤ (g ≫ h) ⁻¹ᵁ US := fun z hz => e₀ (hVV₀ hz)

  have hstdV : (Scheme.Hom.appLE (g ≫ h) US V eV).hom.IsStandardSmoothOfRelativeDimension 1 := by
    have : IsLocalization.Away s Γ(U, U.basicOpen s) := hV₀.isLocalization_basicOpen s
    have heq : Scheme.Hom.appLE (g ≫ h) US (U.basicOpen s) eV =
        Scheme.Hom.appLE (g ≫ h) US V₀ e₀ ≫
          CommRingCat.ofHom (algebraMap Γ(U, V₀) Γ(U, U.basicOpen s)) := by
      rw [RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom, Scheme.Hom.appLE_map]
    show (Scheme.Hom.appLE (g ≫ h) US (U.basicOpen s) eV).hom.IsStandardSmoothOfRelativeDimension 1
    rw [heq]
    exact (RingHom.isStandardSmoothOfRelativeDimension_stableUnderCompositionWithLocalizationAway 1).right
      Γ(U, U.basicOpen s) s _ hstd
  obtain ⟨g₀, hg₀C, hg₀⟩ := RingHom.IsStandardSmoothOfRelativeDimension.exists_etale_mvPolynomial hstdV

  let B := Γ(V', D)
  let φS : Γ(S, US) →+* B := (h.appLE US D hDle).hom
  let ψ : B →+* Γ(U, V) := (g.appLE D V hVle).hom
  have hφψ : ψ.comp φS = (Scheme.Hom.appLE (g ≫ h) US V eV).hom := by
    rw [← Scheme.Hom.appLE_comp_appLE g h US D V hDle hVle]
    rfl
  let t₀ : Γ(U, V) := g₀ (MvPolynomial.X 0)
  let mvEval : MvPolynomial (Fin 1) B →+* Γ(U, V) := MvPolynomial.eval₂Hom ψ (fun _ => t₀)
  have hmvφ : mvEval.comp (MvPolynomial.map φS) = g₀ := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, MvPolynomial.map_C, mvEval, MvPolynomial.eval₂Hom_C]
      rw [← RingHom.comp_apply ψ φS, hφψ, ← hg₀C]
      rfl
    · intro i
      simp only [RingHom.comp_apply, MvPolynomial.map_X, mvEval, MvPolynomial.eval₂Hom_X']
      rw [Subsingleton.elim i 0]
  have hφSet : φS.Etale := h.etale_appLE hUS hD hDle
  have hmapet : (MvPolynomial.map (σ := Fin 1) φS).Etale := by
    let : Algebra Γ(S, US) B := φS.toAlgebra
    let : Algebra (MvPolynomial (Fin 1) Γ(S, US)) (MvPolynomial (Fin 1) B) := MvPolynomial.algebraMvPolynomial
    exact RingHom.Etale.isStableUnderBaseChange Γ(S, US) B (MvPolynomial (Fin 1) Γ(S, US))
      (MvPolynomial (Fin 1) B) hφSet
  have hmvet : mvEval.Etale := by
    have h2 : Etale (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin 1) φS))) :=
      (HasRingHomProperty.Spec_iff (P := @Etale)).mpr hmapet
    have h3 : Etale (Spec.map (CommRingCat.ofHom mvEval) ≫
        Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin 1) φS))) := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hmvφ]
      exact (HasRingHomProperty.Spec_iff (P := @Etale)).mpr hg₀
    exact (HasRingHomProperty.Spec_iff (P := @Etale)).mp
      (MorphismProperty.of_postcomp @Etale (W' := @Etale) _ _ h2 h3)
  let ε : Polynomial B ≃ₐ[B] MvPolynomial (Fin 1) B := (MvPolynomial.uniqueAlgEquiv B (Fin 1)).symm
  let polEval : Polynomial B →+* Γ(U, V) := mvEval.comp (ε : Polynomial B →+* MvPolynomial (Fin 1) B)
  have hpolet : polEval.Etale :=
    RingHom.Etale.stableUnderComposition _ _ (RingHom.Etale.of_bijective ε.bijective) hmvet
  have hpolC : polEval.comp Polynomial.C = ψ := by
    ext b
    have hεC : ε (Polynomial.C b) = MvPolynomial.C b := by
      simpa [Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq] using ε.commutes b
    show mvEval (ε (Polynomial.C b)) = ψ b
    rw [hεC]
    exact MvPolynomial.eval₂Hom_C _ _ _
  have hsurjR : Function.Surjective (g.resLE D V hVle) := by
    intro w
    obtain ⟨z, hzV₀, hz⟩ := (hrsub w.2).2
    have hzV : z ∈ V := (hVmem z).2 ⟨hzV₀, by rw [hz]; exact w.2⟩
    refine ⟨⟨z, hzV⟩, ?_⟩
    apply D.ι.isOpenEmbedding.injective
    exact (congrArg (fun φ : V.toScheme ⟶ V' => φ ⟨z, hzV⟩)
      (Scheme.Hom.resLE_comp_ι g hVle)).trans hz
  exact ⟨D, hD, V, hV, hVle, hyV, hsurjR, polEval, hpolet, hpolC⟩

end WeilConjectures.Etale
end

end
