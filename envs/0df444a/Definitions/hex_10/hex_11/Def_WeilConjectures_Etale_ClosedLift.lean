-- Prove2me | Definitions.hex_10.hex_11.Def_WeilConjectures_Etale_ClosedLift
-- name    : WeilConjectures_Etale_ClosedLift
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-26T05:45:44.063117+00:00
-- url     : https://prove2.me/theorems/101121e8-932d-5805-81b2-7a906c2850c8
-- title:
--   Lifting étale neighbourhoods along a closed immersion
-- statement:
--   Let $i\colon Z\to X$ be a closed immersion of schemes, $W\to Z$ an étale morphism and $w\in W$.
--
--   Then there exist an étale morphism $V\to X$ and an open immersion $V\times_XZ\to W$ over $Z$ whose image contains $w$.
--
--   The proof reduces to affine schemes, where it is the lifting of standard étale algebras along the surjection $R\to R/I$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 46.2 (tag 04FW), p. 68. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_b7.hex_d8.Def_WeilConjectures_Etale_ClosedComplement
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek
import Definitions.hex_b7.hex_e8.Def_WeilConjectures_Etale_OpenClosedPoints
import Definitions.hex_fc.hex_44.Def_WeilConjectures_Etale_OpenImmersion
import Definitions.hex_17.hex_09.Def_WeilConjectures_Etale_PointUlift
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_26.hex_ed.Def_WeilConjectures_Etale_StalkPullback
import Definitions.hex_70.hex_aa.Def_WeilConjectures_Etale_StandardEtaleLift

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Lifting étale neighbourhoods along a closed immersion -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TensorProduct

namespace WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false

lemma isPullback_tensor (R A B : Type u) [CommRing R] [CommRing A] [CommRing B] [Algebra R A]
    [Algebra R B] :
    IsPullback (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight.toRingHom :
        B →+* A ⊗[R] B)))
      (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom : A →+* A ⊗[R] B)))
      (Spec.map (CommRingCat.ofHom (algebraMap R B)))
      (Spec.map (CommRingCat.ofHom (algebraMap R A))) :=
  (isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct R A B)).flip

lemma comp_comp_condition {T A B C D : Scheme.{u}} (p : T ⟶ A) (f₁ : A ⟶ B) (w : B ⟶ C)
    (f₂ : A ⟶ D) (z : D ⟶ C) (q : T ⟶ D) (hc : f₁ ≫ w = f₂ ≫ z) (h : p ≫ f₂ = q) :
    (p ≫ f₁) ≫ w = q ≫ z := by
  rw [Category.assoc, hc, ← Category.assoc, h]

variable {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]

set_option maxHeartbeats 1000000 in

theorem exists_etale_pullback_openImmersion (W : Z.Etale) (w : W.left) :
    ∃ (V : X.Etale) (a : pullback V.hom i ⟶ W.left), IsOpenImmersion a ∧
      a ≫ W.hom = pullback.snd V.hom i ∧ w ∈ Set.range a := by

  obtain ⟨R, ι, hι, hxι, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (x := i (W.hom w)) (U := ⊤) trivial

  obtain ⟨I, e, he⟩ := (IsClosedImmersion.Spec_iff (f := pullback.fst ι i)).1 inferInstance

  have hw : w ∈ Set.range (pullback.fst W.hom (pullback.snd ι i)) := by
    rw [IsOpenImmersion.range_pullbackFst]
    change W.hom w ∈ Set.range (pullback.snd ι i)
    rw [IsOpenImmersion.range_pullbackSnd]
    exact hxι
  obtain ⟨w', hw'⟩ := hw
  obtain ⟨S, ιS, hιS, ⟨w'', hw''⟩, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (x := w') (U := ⊤) trivial

  let φs : Spec S ⟶ Spec (.of (R ⧸ I)) := ιS ≫ pullback.snd W.hom (pullback.snd ι i) ≫ e.hom
  have : Etale φs := by
    have : Etale (pullback.snd W.hom (pullback.snd ι i)) := inferInstance
    infer_instance
  let φ : CommRingCat.of (R ⧸ I) ⟶ S := Spec.preimage φs
  have hφ : φ.hom.Etale := by
    rw [← HasRingHomProperty.Spec_iff (P := @Etale), Spec.map_preimage]
    infer_instance
  let : Algebra (R ⧸ I) S := φ.hom.toAlgebra
  have : Algebra.Etale (R ⧸ I) S := hφ

  obtain ⟨P', s, hs, ⟨E⟩⟩ := exists_liftEtale R (R ⧸ I) S Ideal.Quotient.mk_surjective
    w''.asIdeal

  have sq₁ := isPullback_tensor R (R ⧸ I) P'.Ring
  have sq₂ : IsPullback
      (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight.toRingHom :
        P'.Ring →+* (R ⧸ I) ⊗[R] P'.Ring)))
      (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom :
        (R ⧸ I) →+* (R ⧸ I) ⊗[R] P'.Ring)) ≫ e.inv)
      (Spec.map (CommRingCat.ofHom (algebraMap R P'.Ring))) (pullback.fst ι i) :=
    sq₁.of_iso (Iso.refl _) (Iso.refl _) e.symm (Iso.refl _) (by simp) (by simp) (by simp)
      (by rw [he]; simp)
  have sq := sq₂.paste_vert (IsPullback.of_hasPullback ι i)
  have hV : Etale (Spec.map (CommRingCat.ofHom (algebraMap R P'.Ring)) ≫ ι) := by
    have : Etale (Spec.map (CommRingCat.ofHom (algebraMap R P'.Ring))) := by
      rw [HasRingHomProperty.Spec_iff (P := @Etale)]
      exact RingHom.etale_algebraMap.2 inferInstance
    infer_instance
  let V : X.Etale := MorphismProperty.Over.mk ⊤ _ hV

  let ES : Spec (.of (Localization.Away s)) ⟶ Spec S :=
    Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away s)))
  let EE : Spec (.of ((R ⧸ I) ⊗[R] P'.Ring)) ⟶ Spec (.of (Localization.Away s)) :=
    Spec.map (CommRingCat.ofHom E.symm.toRingHom)
  have : IsIso (CommRingCat.ofHom E.symm.toRingHom) :=
    (RingEquiv.toCommRingCatIso E.symm.toRingEquiv).isIso_hom
  have : IsIso EE := inferInstance
  let m := (EE ≫ ES ≫ ιS) ≫ pullback.fst W.hom (pullback.snd ι i)
  have key : m ≫ W.hom = (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom :
        (R ⧸ I) →+* (R ⧸ I) ⊗[R] P'.Ring)) ≫ e.inv) ≫ pullback.snd ι i := by
    have h₁ : EE ≫ ES ≫ ιS ≫ pullback.snd W.hom (pullback.snd ι i) =
        Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom :
          (R ⧸ I) →+* (R ⧸ I) ⊗[R] P'.Ring)) ≫ e.inv := by
      rw [← cancel_mono e.hom, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
        e.inv_hom_id, Category.comp_id]
      change EE ≫ ES ≫ φs = _
      rw [← Spec.map_preimage φs]
      change Spec.map _ ≫ Spec.map _ ≫ Spec.map φ = _
      rw [← Spec.map_comp, ← Spec.map_comp]
      congr 1
      ext x
      change E.symm (algebraMap S (Localization.Away s) (φ x)) =
        (x ⊗ₜ[R] (1 : P'.Ring) : (R ⧸ I) ⊗[R] P'.Ring)
      rw [show φ x = algebraMap (R ⧸ I) S x from rfl, ← IsScalarTower.algebraMap_apply,
        AlgEquiv.commutes]
      rfl
    exact comp_comp_condition _ _ _ _ _ _ pullback.condition h₁
  refine ⟨V, sq.isoPullback.inv ≫ m, inferInstance, ?_, ?_⟩
  · rw [Category.assoc, key]
    exact sq.isoPullback_inv_snd
  · obtain ⟨q, hq⟩ : ∃ q : Spec (.of (Localization.Away s)), ES q = w'' := by
      have h : w'' ∈ Set.range (PrimeSpectrum.comap (algebraMap S (Localization.Away s))) := by
        rw [PrimeSpectrum.localization_away_comap_range (Localization.Away s) s]
        exact hs
      obtain ⟨q, hq⟩ := h
      exact ⟨q, hq⟩
    obtain ⟨t, ht⟩ : ∃ t, EE t = q := ⟨(inv EE) q, by
      rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]; rfl⟩
    refine ⟨sq.isoPullback.hom t, ?_⟩
    change (sq.isoPullback.hom ≫ sq.isoPullback.inv ≫ m) t = w
    rw [Iso.hom_inv_id_assoc]
    change (pullback.fst W.hom (pullback.snd ι i)) (ιS (ES (EE t))) = w
    rw [ht, hq, hw'', hw']

end WeilConjectures.Etale


