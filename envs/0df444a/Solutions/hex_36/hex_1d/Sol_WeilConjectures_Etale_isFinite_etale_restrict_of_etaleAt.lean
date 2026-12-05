-- Prove2me | solution 1 for WeilConjectures.Etale.isFinite_etale_restrict_of_etaleAt
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:21:47.303801+00:00
-- url     : https://prove2.me/submissions/1f15613d-fcab-40e3-bfeb-068151450497

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.isFinite_etale_restrict_of_etaleAt`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace WeilConjectures.Etale

/-- A finite algebra étale over an open gives a finite étale morphism there -/
theorem _root_.solution (R C : Type) [CommRing R] [CommRing C] [Algebra R C]
    [Module.Finite R C] [Algebra.FinitePresentation R C] (U : (Spec (CommRingCat.of R)).Opens)
    (het : ∀ (Q : Ideal C) [hQ : Q.IsPrime],
      (Spec.map (CommRingCat.ofHom (algebraMap R C))) ⟨Q, hQ⟩ ∈ U → Algebra.IsEtaleAt R Q) :
    IsFinite (Spec.map (CommRingCat.ofHom (algebraMap R C)) ∣_ U) ∧
      Etale (Spec.map (CommRingCat.ofHom (algebraMap R C)) ∣_ U) := by
  classical
  set f := Spec.map (CommRingCat.ofHom (algebraMap R C))
  have hfin : IsFinite f := by
    rw [IsFinite.SpecMap_iff]
    exact RingHom.finite_algebraMap.mpr inferInstance
  refine ⟨MorphismProperty.of_isPullback (isPullback_morphismRestrict f U).flip hfin, ?_⟩

  set S := f ⁻¹ᵁ U
  let EL : (Spec (CommRingCat.of C)).Opens := ⟨Algebra.etaleLocus R C, Algebra.isOpen_etaleLocus⟩
  let j := fun c : C ↦ Spec.map (CommRingCat.ofHom (algebraMap C (Localization.Away c)))
  let ι := fun c : {c : C // (j c).opensRange ≤ S ⊓ EL} ↦ S.ι ⁻¹ᵁ (j c.1).opensRange
  have hcov : iSup ι = ⊤ := by
    rw [eq_top_iff]
    rintro x -
    have hxS : S.ι x ∈ S := by
      have := S.range_ι
      rw [← SetLike.mem_coe, ← this]
      exact ⟨x, rfl⟩
    have hxE : S.ι x ∈ EL := @het (S.ι x).asIdeal (S.ι x).isPrime hxS
    obtain ⟨W, ⟨c, rfl⟩, hxW, hWle⟩ :=
      (Opens.isBasis_iff_nbhd.mp PrimeSpectrum.isBasis_basic_opens) (show S.ι x ∈ S ⊓ EL from ⟨hxS, hxE⟩)
    have hjc : (j c).opensRange = PrimeSpectrum.basicOpen c :=
      Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of C) c
    refine Opens.mem_iSup.mpr ⟨⟨c, hjc ▸ hWle⟩, ?_⟩
    change S.ι x ∈ (j c).opensRange
    rw [hjc]
    exact hxW
  haveI : IsZariskiLocalAtSource @Etale :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @Etale) (Q := @RingHom.Etale)
  have hS : Etale (S.ι ≫ f) := by
    rw [IsZariskiLocalAtSource.iff_of_iSup_eq_top (P := @Etale) ι hcov]
    intro c
    have hrange : Set.range ((ι c).ι ≫ S.ι) ⊆ Set.range (j c.1) := by
      rintro _ ⟨y, rfl⟩
      exact y.2
    let l := IsOpenImmersion.lift (j c.1) ((ι c).ι ≫ S.ι) hrange
    have hl : l ≫ j c.1 = (ι c).ι ≫ S.ι := IsOpenImmersion.lift_fac _ _ _
    have hEtc : Algebra.Etale R (Localization.Away c.1) :=
      Algebra.basicOpen_subset_etaleLocus_iff_etale.mp (by
        have h := c.2
        rw [Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of C) c.1] at h
        intro p hp
        exact (h hp).2)
    have hjf : j c.1 ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away c.1))) := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq]
    have hEj : Etale (j c.1 ≫ f) := by
      rw [hjf, HasRingHomProperty.Spec_iff (P := @Etale)]
      exact RingHom.etale_algebraMap.mpr hEtc
    rw [← Category.assoc, ← hl, Category.assoc]
    infer_instance
  haveI : Etale ((f ∣_ U) ≫ U.ι) := by
    rw [morphismRestrict_ι]
    exact hS
  exact Etale.of_comp (f ∣_ U) U.ι

end WeilConjectures.Etale
end

end
