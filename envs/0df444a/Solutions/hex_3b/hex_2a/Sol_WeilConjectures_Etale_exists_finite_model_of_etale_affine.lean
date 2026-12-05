-- Prove2me | solution 1 for WeilConjectures.Etale.exists_finite_model_of_etale_affine
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T00:37:29.243785+00:00
-- url     : https://prove2.me/submissions/aec97382-fb14-428f-9bea-14c2d98931c1

import Mathlib
import Definitions.hex_4b.hex_d8.Def_WeilConjectures_PoincareDuality_TraceFKQfTrace

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_finite_model_of_etale_affine`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace WeilConjectures.Etale.RST2d1z

theorem quasiFinite_of_etale (R S : Type) [CommRing R] [CommRing S] [Algebra R S] [Algebra.Etale R S] :
    Algebra.QuasiFinite R S :=
  ⟨fun _ _ ↦ Algebra.FormallyUnramified.finite_of_free _ _⟩

theorem exists_finite_subalgebra (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.FiniteType R S] [Algebra.QuasiFinite R S] :
    ∃ T : Subalgebra R S, Module.Finite R T ∧ ∃ (ι : Type) (_ : Finite ι) (t : ι → T),
      Ideal.span (Set.range fun i ↦ (t i : S)) = ⊤ ∧
        ∀ i, Function.Bijective (Localization.awayMap T.val.toRingHom (t i)) := by
  classical
  have key : ∀ q : PrimeSpectrum S, ∃ T : Subalgebra R S, T.toSubmodule.FG ∧ ∃ r : T,
      r.1 ∉ q.asIdeal ∧ Function.Bijective (Localization.awayMap T.val.toRingHom r) :=
    fun q ↦ Algebra.QuasiFiniteAt.exists_fg_and_exists_notMem_and_awayMap_bijective q.asIdeal
  choose T hT r hr hb using key
  have hspan : Ideal.span (Set.range fun q ↦ (r q : S)) = ⊤ := by
    by_contra h
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ h
    exact hr ⟨m, hm.isPrime⟩ (hle (Ideal.subset_span ⟨⟨m, hm.isPrime⟩, rfl⟩))
  obtain ⟨s₀, hs₀sub, hs₀⟩ := (Ideal.span_eq_top_iff_finite _).1 hspan
  have hQ : ∀ x ∈ s₀, ∃ q, (r q : S) = x := fun x hx ↦ hs₀sub hx
  choose Q hQ using hQ
  let qs : Finset (PrimeSpectrum S) := s₀.attach.image fun x ↦ Q x.1 x.2
  choose G hG using fun q ↦ hT q
  let gens : Finset S := qs.biUnion G
  let T' := Algebra.adjoin R (gens : Set S)
  have hTle : ∀ q ∈ qs, T q ≤ T' := by
    intro q hq y hy
    have hy' : y ∈ (T q).toSubmodule := hy
    rw [← hG q] at hy'
    refine (Submodule.span_le.2 ?_ : Submodule.span R (G q : Set S) ≤ T'.toSubmodule) hy'
    intro z hz
    exact Algebra.subset_adjoin (Finset.mem_biUnion.2 ⟨q, hq, hz⟩)
  have hint : ∀ x ∈ (gens : Set S), IsIntegral R x := by
    intro x hx
    obtain ⟨q, -, hxq⟩ := Finset.mem_biUnion.1 hx
    have hxT : x ∈ T q := by
      have : x ∈ (T q).toSubmodule := by rw [← hG q]; exact Submodule.subset_span hxq
      exact this
    have : Module.Finite R (T q) := Module.Finite.iff_fg.2 (hT q)
    exact (Algebra.IsIntegral.isIntegral (⟨x, hxT⟩ : T q)).map (T q).val
  have hfin : Module.Finite R T' := Module.Finite.iff_fg.2 (fg_adjoin_of_finite gens.finite_toSet hint)
  refine ⟨T', hfin, qs, inferInstance, fun q ↦ Subalgebra.inclusion (hTle q.1 q.2) (r q.1), ?_, ?_⟩
  · rw [eq_top_iff, ← hs₀]
    refine Ideal.span_le.2 fun x hx ↦ Ideal.subset_span ?_
    refine ⟨⟨Q x hx, Finset.mem_image.2 ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩⟩, ?_⟩
    exact hQ x hx
  · intro q
    refine ⟨?_, ?_⟩
    · rw [Localization.awayMap_injective_iff]
      intro a ha
      exact ⟨0, by simpa using Subtype.ext ha⟩
    · rw [Localization.awayMap_surjective_iff]
      intro a
      obtain ⟨b, m, hbm⟩ := (Localization.awayMap_surjective_iff).1 (hb q.1).2 a
      exact ⟨Subalgebra.inclusion (hTle q.1 q.2) b, m, hbm⟩

theorem isOpenImmersion_SpecMap_of_cover {T S : CommRingCat.{0}} (φ : T ⟶ S) {ι : Type} (t : ι → T)
    (hspan : Ideal.span (Set.range fun i ↦ φ.hom (t i)) = ⊤)
    (hb : ∀ i, Function.Bijective (Localization.awayMap φ.hom (t i))) :
    IsOpenImmersion (Spec.map φ) := by
  let f := Spec.map φ
  let D : ι → (Spec T).Opens := fun i ↦ PrimeSpectrum.basicOpen (t i)
  let V : (Spec T).Opens := ⨆ i, D i
  have hpre : f ⁻¹ᵁ V = ⊤ := by
    refine top_unique fun x _ ↦ ?_
    by_contra hx
    have hle : Ideal.span (Set.range fun i ↦ φ.hom (t i)) ≤ x.asIdeal := by
      refine Ideal.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      by_contra hi
      exact hx (TopologicalSpace.Opens.mem_iSup.2 ⟨i, hi⟩)
    rw [hspan] at hle
    exact x.2.ne_top (top_le_iff.1 hle)
  have hiso : ∀ i, IsIso (f ∣_ D i) := by
    intro i
    have : IsIso (Spec.map (CommRingCat.ofHom (Localization.awayMap φ.hom (t i)))) := by
      have : IsIso (CommRingCat.ofHom (Localization.awayMap φ.hom (t i))) :=
        (RingEquiv.ofBijective _ (hb i)).toCommRingCatIso.isIso_hom
      infer_instance
    exact ((MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff
      (SpecMapRestrictBasicOpenIso φ (t i))).2 this
  have hV : IsOpenImmersion (f ∣_ V) := by
    let W : ι → V.toScheme.Opens := fun i ↦ V.ι ⁻¹ᵁ D i
    have hW : iSup W = ⊤ := by
      refine top_unique fun x _ ↦ ?_
      obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 x.2
      exact TopologicalSpace.Opens.mem_iSup.2 ⟨i, hi⟩
    refine (IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @IsOpenImmersion) W hW).2 fun i ↦ ?_
    have hD : V.ι ''ᵁ W i = D i := by
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
      exact inf_eq_right.2 (le_iSup D i)
    have e := morphismRestrictRestrict f V (W i)
    refine (MorphismProperty.arrow_mk_iso_iff (P := @IsOpenImmersion) e).2 ?_
    rw [hD]
    have := hiso i
    infer_instance
  have hI : IsIso (f ⁻¹ᵁ V).ι := by
    rw [hpre]
    exact inferInstanceAs (IsIso (Scheme.topIso _).hom)
  have hf : f = inv (f ⁻¹ᵁ V).ι ≫ (f ∣_ V) ≫ V.ι := by
    rw [morphismRestrict_ι, IsIso.inv_hom_id_assoc]
  change IsOpenImmersion f
  rw [hf]
  infer_instance

end WeilConjectures.Etale.RST2d1z

open WeilConjectures.Etale.RST2d1z in
open WeilConjectures WeilConjectures.Etale in

/-- An étale affine scheme has a model with finite compactification -/
theorem _root_.solution {R : CommRingCat.{0}}
    {X : Scheme.{0}} [IsAffine X] (u : X ⟶ Spec R) [Etale u] :
    ∃ c : WeilConjectures.PoincareDuality.TraceFK.Model u, IsFinite c.p := by
  let S : CommRingCat.{0} := Γ(X, ⊤)
  let φ : R ⟶ S := Spec.preimage (X.isoSpec.inv ≫ u)
  have hφ : Spec.map φ = X.isoSpec.inv ≫ u := Spec.map_preimage _
  have hE : Etale (Spec.map φ) := by rw [hφ]; infer_instance
  have hEr : φ.hom.Etale := (HasRingHomProperty.Spec_iff (P := @Etale)).1 hE
  let _ : Algebra R S := φ.hom.toAlgebra
  have : Algebra.Etale R S := hEr
  have : Algebra.FiniteType R S := inferInstance
  have : Algebra.QuasiFinite R S := quasiFinite_of_etale R S
  obtain ⟨T, hTf, ι, _, t, hspan, hb⟩ := exists_finite_subalgebra R S
  let ψ : CommRingCat.of T ⟶ S := CommRingCat.ofHom T.val.toRingHom
  have hO : IsOpenImmersion (Spec.map ψ) :=
    isOpenImmersion_SpecMap_of_cover ψ t hspan hb
  let α : R ⟶ CommRingCat.of T := CommRingCat.ofHom (algebraMap R T)
  have hαψ : α ≫ ψ = φ := by
    ext x
    rfl
  have hfin : IsFinite (Spec.map α) := by
    rw [IsFinite.SpecMap_iff]
    exact RingHom.finite_algebraMap.2 hTf
  have hfac : (X.isoSpec.hom ≫ Spec.map ψ) ≫ Spec.map α = u := by
    rw [Category.assoc, ← Spec.map_comp, hαψ, hφ, Iso.hom_inv_id_assoc]
  exact ⟨WeilConjectures.PoincareDuality.TraceFK.Model.mk (Spec (CommRingCat.of T))
    (X.isoSpec.hom ≫ Spec.map ψ) (Spec.map α) hfac, hfin⟩
end

end
