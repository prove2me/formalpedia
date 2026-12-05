-- Prove2me | solution 1 for AlgebraicGeometry.exists_ne_zero_forall_isPreconnected_fibre_of_smooth
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:55:04.790815+00:00
-- url     : https://prove2.me/submissions/eab4b07e-9a30-484f-8ebf-dd9794fb9c60

import Mathlib
import Theorems.hex_e9.hex_2e.Thm_Algebra_exists_forall_isPreirreducible_fibre_of_etale_of_isDomain_tensor
import Theorems.hex_6e.hex_91.Thm_Algebra_isDomain_and_injective_of_isDomain_algebraicClosure_tensor
import Theorems.hex_a2.hex_2d.Thm_AlgebraicGeometry_Smooth_exists_etale_coordinates
import Theorems.hex_2b.hex_a7.Thm_AlgebraicGeometry_exists_isOpen_forall_fibre_nowhereDense_of_smooth
import Theorems.hex_0a.hex_06.Thm_AlgebraicGeometry_isDomain_algebraicClosure_tensor_of_irreducibleSpace_pullback

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `AlgebraicGeometry.exists_ne_zero_forall_isPreconnected_fibre_of_smooth`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

attribute [local instance] MvPolynomial.algebraMvPolynomial

/-- Connected fibres over a dense open from geometric irreducibility of the generic fibre -/
theorem _root_.solution
    {R : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of R)) [Smooth f] [QuasiCompact f]
    (hirr : IrreducibleSpace ↥(pullback f (Spec.map (CommRingCat.ofHom
      (algebraMap R (AlgebraicClosure (FractionRing R))))))) :
    ∃ a : R, a ≠ 0 ∧ ∀ p : PrimeSpectrum R, a ∉ p.asIdeal → _root_.IsPreconnected (f ⁻¹' {p}) := by
  classical
  by_cases hX : IsEmpty X
  · refine ⟨1, one_ne_zero, fun p _ => ?_⟩
    have : f ⁻¹' {p} = ∅ := Set.eq_empty_of_isEmpty _
    rw [this]
    exact isPreconnected_empty
  obtain ⟨x⟩ := not_isEmpty_iff.mp hX
  obtain ⟨S₀, hS₀, W, hW, hxW, e, d, t, ht⟩ := AlgebraicGeometry.Smooth.exists_etale_coordinates f x

  let ψ₀ : R →+* Γ(X, W) := (f.appLE ⊤ W le_top).hom.comp (Scheme.ΓSpecIso (.of R)).inv.hom
  let _ : Algebra R Γ(X, W) := ψ₀.toAlgebra
  let ρ : R →+* Γ(Spec (.of R), S₀) :=
    ((Spec (.of R)).presheaf.map (homOfLE (le_top : S₀ ≤ ⊤)).op).hom.comp (Scheme.ΓSpecIso (.of R)).inv.hom
  have hres : ((Spec (.of R)).presheaf.map (homOfLE (le_top : S₀ ≤ ⊤)).op).hom.Etale := by
    have := HasRingHomProperty.appLE @Etale (𝟙 (Spec (.of R))) inferInstance
      ⟨⊤, isAffineOpen_top _⟩ ⟨S₀, hS₀⟩ le_top
    simpa [Scheme.Hom.appLE] using this
  have hρ : ρ.Etale := RingHom.Etale.stableUnderComposition _ _
    (RingHom.Etale.of_bijective (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).inv)) hres
  have hmapρ : (MvPolynomial.map (σ := Fin d) ρ).Etale := by
    let _ := ρ.toAlgebra
    exact RingHom.Etale.isStableUnderBaseChange R _ (MvPolynomial (Fin d) R) (MvPolynomial (Fin d) _) hρ
  have hcomp : (MvPolynomial.aeval (R := R) t).toRingHom =
      (MvPolynomial.eval₂Hom (f.appLE S₀ W e).hom t).comp (MvPolynomial.map ρ) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_C, RingHom.coe_comp,
        Function.comp_apply, MvPolynomial.map_C, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C]
      show ψ₀ r = (f.appLE S₀ W e).hom (ρ r)
      have hmap := Scheme.Hom.map_appLE f e (homOfLE (le_top : S₀ ≤ ⊤)).op
      exact congrArg (fun φ => φ.hom ((Scheme.ΓSpecIso (.of R)).inv.hom r)) hmap.symm
    · intro i
      simp
  have ht' : (MvPolynomial.aeval (R := R) t).toRingHom.Etale := by
    rw [hcomp]
    exact RingHom.Etale.stableUnderComposition _ _ hmapρ ht

  have hdom := AlgebraicGeometry.isDomain_algebraicClosure_tensor_of_irreducibleSpace_pullback f hirr W hW
    ⟨x, hxW⟩ rfl
  obtain ⟨a₀, b, ha₀, hb, hfib⟩ := Algebra.exists_forall_isPreirreducible_fibre_of_etale_of_isDomain_tensor t ht' hdom
  let _ : Algebra (MvPolynomial (Fin d) R) Γ(X, W) := (MvPolynomial.aeval (R := R) t).toRingHom.toAlgebra
  have : Algebra.Etale (MvPolynomial (Fin d) R) Γ(X, W) := ht'
  have : IsScalarTower R (MvPolynomial (Fin d) R) Γ(X, W) :=
    IsScalarTower.of_algebraMap_eq fun r => (MvPolynomial.aeval_C t r).symm
  have : Module.Flat R Γ(X, W) := Module.Flat.trans R (MvPolynomial (Fin d) R) Γ(X, W)
  obtain ⟨hBdom, hψinj⟩ := Algebra.isDomain_and_injective_of_isDomain_algebraicClosure_tensor hdom

  let toSpec : PrimeSpectrum Γ(X, W) → Spec Γ(X, W) := fun Q => Q
  have hfromf : ∀ Q : PrimeSpectrum Γ(X, W),
      f (hW.fromSpec (toSpec Q)) = PrimeSpectrum.comap (algebraMap R Γ(X, W)) Q := by
    have h : hW.fromSpec ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R Γ(X, W))) := by
      rw [← IsAffineOpen.SpecMap_appLE_fromSpec f (isAffineOpen_top _) hW le_top,
        IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
      rfl
    intro Q
    rw [← Scheme.Hom.comp_apply, h]
    rfl
  let η : PrimeSpectrum R := ⟨⊥, Ideal.isPrime_bot⟩
  have hη : closure ({η} : Set (PrimeSpectrum R)) = Set.univ := Set.eq_univ_of_forall fun q =>
    specializes_iff_mem_closure.mp ((PrimeSpectrum.le_iff_specializes η q).mp bot_le)

  let D : Set X := (X.basicOpen b : Set X)
  have hDimg : (fun Q => hW.fromSpec (toSpec Q)) ''
      (PrimeSpectrum.basicOpen b : Set (PrimeSpectrum Γ(X, W))) = D :=
    congrArg (fun U : X.Opens => (U : Set X)) (hW.fromSpec_image_basicOpen b)
  have hz₀ : hW.fromSpec (toSpec ⟨⊥, Ideal.isPrime_bot⟩) ∈ D ∧
      f (hW.fromSpec (toSpec ⟨⊥, Ideal.isPrime_bot⟩)) = η := by
    refine ⟨hDimg ▸ ⟨_, ?_, rfl⟩, ?_⟩
    · show b ∉ (⊥ : Ideal Γ(X, W))
      simpa using hb
    · rw [hfromf]
      refine PrimeSpectrum.ext (Ideal.ext fun r => ?_)
      show algebraMap R Γ(X, W) r ∈ (⊥ : Ideal Γ(X, W)) ↔ r ∈ (⊥ : Ideal R)
      simp only [Ideal.mem_bot]
      exact (map_eq_zero_iff _ hψinj)
  have hgenirr : IsIrreducible (f ⁻¹' {η}) := by
    let m := Spec.map (CommRingCat.ofHom (algebraMap R (AlgebraicClosure (FractionRing R))))
    have hm : ∀ z, m z = η := by
      intro z
      refine PrimeSpectrum.ext (Ideal.ext fun r => ?_)
      show algebraMap R _ r ∈ z.asIdeal ↔ r ∈ (⊥ : Ideal R)
      have hz : z.asIdeal = ⊥ := by
        rcases Ideal.eq_bot_or_top z.asIdeal with h | h
        · exact h
        · exact absurd h z.isPrime.ne_top
      rw [hz, Ideal.mem_bot, Ideal.mem_bot]
      refine map_eq_zero_iff _ ?_
      rw [IsScalarTower.algebraMap_eq R (FractionRing R) (AlgebraicClosure (FractionRing R))]
      exact (algebraMap (FractionRing R) _).injective.comp (IsFractionRing.injective R _)
    have himg : pullback.fst f m '' Set.univ = f ⁻¹' {η} := by
      ext y
      constructor
      · rintro ⟨z, -, rfl⟩
        show f (pullback.fst f m z) = η
        rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply, hm]
      · intro hy
        obtain ⟨w⟩ : Nonempty (Spec (CommRingCat.of (AlgebraicClosure (FractionRing R)))) := inferInstance
        obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := m) y w
          (by rw [hm]; exact hy)
        exact ⟨z, Set.mem_univ _, hz⟩
    rw [← himg]
    exact (IrreducibleSpace.isIrreducible_univ _).image _ (pullback.fst f m).continuous.continuousOn
  have hgen : ∀ W' : Set X, IsOpen W' → (W' ∩ f ⁻¹' {η}).Nonempty → ¬ W' ∩ f ⁻¹' {η} ⊆ Dᶜ := by
    intro W' hW' hne hsub
    have hDo : IsOpen D := (X.basicOpen b).isOpen
    obtain ⟨y, hyη, hyW', hyD⟩ := hgenirr.2 W' D hW' hDo (by rwa [Set.inter_comm] at hne)
      ⟨_, hz₀.2, hz₀.1⟩
    exact hsub ⟨hyW', hyη⟩ hyD
  obtain ⟨V, hV, hηV, hVfib⟩ := AlgebraicGeometry.exists_isOpen_forall_fibre_nowhereDense_of_smooth f η hη
    Dᶜ (X.basicOpen b).isOpen.isClosed_compl hgen
  obtain ⟨_, ⟨_, ⟨a₂, rfl⟩, rfl⟩, hηa₂, ha₂V⟩ := PrimeSpectrum.isBasis_basic_opens.mem_nhds_iff.mp (hV.mem_nhds hηV)
  have ha₂ : a₂ ≠ 0 := fun h => hηa₂ (by rw [h]; exact zero_mem _)
  refine ⟨a₀ * a₂, mul_ne_zero ha₀ ha₂, fun p hp => ?_⟩
  have hpa₀ : a₀ ∉ p.asIdeal := fun h => hp (p.asIdeal.mul_mem_right a₂ h)
  have hpV : p ∈ V := ha₂V (fun h => hp (p.asIdeal.mul_mem_left a₀ h))

  have hDp : IsPreirreducible (D ∩ f ⁻¹' {p}) := by
    have himg : (fun Q => hW.fromSpec (toSpec Q)) '' {Q : PrimeSpectrum Γ(X, W) | PrimeSpectrum.comap (algebraMap R Γ(X, W)) Q = p ∧
        b ∉ Q.asIdeal} = D ∩ f ⁻¹' {p} := by
      ext y
      constructor
      · rintro ⟨Q, ⟨hQp, hQb⟩, rfl⟩
        exact ⟨hDimg ▸ ⟨Q, hQb, rfl⟩, by show f _ = p; rw [hfromf, hQp]⟩
      · rintro ⟨hyD, hyp⟩
        rw [← hDimg] at hyD
        obtain ⟨Q, hQb, rfl⟩ := hyD
        exact ⟨Q, ⟨(hfromf Q).symm.trans hyp, hQb⟩, rfl⟩
    rw [← himg]
    exact (hfib p hpa₀).image _ hW.fromSpec.continuous.continuousOn
  have hdense : f ⁻¹' {p} ⊆ closure (D ∩ f ⁻¹' {p}) := by
    intro z hz
    rw [mem_closure_iff]
    intro O hO hzO
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    refine hVfib p hpV O hO ⟨z, hzO, hz⟩ ?_
    rintro y ⟨hyO, hyp⟩ hyD
    exact (Set.eq_empty_iff_forall_notMem.mp hempty) y ⟨hyO, hyD, hyp⟩
  have hcl : closure (f ⁻¹' {p}) = closure (D ∩ f ⁻¹' {p}) :=
    subset_antisymm (closure_minimal hdense isClosed_closure) (closure_mono Set.inter_subset_right)
  have : IsPreirreducible (f ⁻¹' {p}) := by
    rw [← isPreirreducible_iff_closure, hcl, isPreirreducible_iff_closure]
    exact hDp
  exact this.isPreconnected

end
