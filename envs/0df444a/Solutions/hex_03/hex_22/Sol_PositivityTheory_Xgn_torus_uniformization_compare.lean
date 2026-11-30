-- Prove2me | solution 1 for PositivityTheory.Xgn.torus_uniformization_compare
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:50:04.311666+00:00
-- url     : https://prove2.me/submissions/515413d8-a592-452d-8c06-a9b295007c5c

import Mathlib
import Definitions.hex_1b.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ToXQFst
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_8d.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLie
import Definitions.hex_b5.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CharValMultiplicativeStatement
import Definitions.hex_d4.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackEquivalence
import Definitions.hex_04.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsSemiAbelianOfProperGenericTorusExtensionSpecialFiber
import Definitions.hex_55.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SplitTorusHomProperTrivialField
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_29.hex_75.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_TorusUniformizationCompare
import Theorems.hex_15.hex_23.Thm_PositivityTheory_Xgn_TorusUniformizationCompare_full
import Theorems.hex_55.hex_8b.Thm_PositivityTheory_Xgn_TorusUniformizationCompare_cv_inj
import Theorems.hex_1a.hex_fb.Thm_PositivityTheory_Xgn_TorusUniformizationCompare_cv_surj
import Theorems.hex_ca.hex_66.Thm_PositivityTheory_Xgn_TorusUniformizationCompare_cv_one
import Theorems.hex_09.hex_2b.Thm_PositivityTheory_Xgn_TorusUniformizationCompare_cv_nat
import Theorems.hex_cf.hex_0f.Thm_P2M_PositivityTheory_Xgn_TorusUniformizationCompare_spMap_comp__8a7a189bd275
import Theorems.hex_51.hex_79.Thm_PositivityTheory_Xgn_TorusUniformizationCompare_exists_pullback_ext
import Theorems.hex_0b.hex_6b.Thm_PositivityTheory_Xgn_TorusUniformizationCompare_ker_iff
import Theorems.hex_16.hex_d7.Thm_PositivityTheory_Xgn_TorusUniformizationCompare_left_cancel
import Theorems.hex_8b.hex_6d.Thm_GlobalTheory_CompanionTheory_Ar_TorusUnif_toXQ_fst
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_da.hex_62.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_cancel
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CompanionTheory.Ar.TorusUnif.toXQ_fst
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.TorusUnif
open scoped CategoryTheory.Obj
open PositivityTheory.Xgn.TorusUniformizationCompare
namespace PositivityTheory.Xgn
theorem _root_.solution : ∀ (X Z' : Scheme.{0}) (G : Over X) [GrpObj G] (G' : Over Z') [GrpObj G'] (ρ : Z' ⟶ X)
    (Φ : G'.left ⟶ G.left), IsGrpPullback G' G ρ Φ → ∀ (Xc : Type) [AddCommGroup Xc] [Module.Free ℤ Xc] [Module.Finite ℤ Xc]
    (u : splitTorus Z' Xc ⟶ G') [IsMonHom u] (L k : Type) [Field L] [Field k] [Algebra L k] (x : Sp k ⟶ Z') (zL : Sp L ⟶ X),
    x ≫ ρ = spMap (algebraMap L k) ≫ zL → ∀ (GK : Over (Sp L)) [GrpObj GK] (φ : GK.left ⟶ G.left),
    IsGrpPullback GK G zL φ → ∀ τ : TorusExtension GK,
    (∀ (A : Type) [CommRing A] (g : k →+* A) (t : Over.mk (spMap g ≫ x) ⟶ splitTorus Z' Xc), t ≫ u = 1 → t = 1) →
    (∀ (Gk : Over (Sp k)) [GrpObj Gk] (ψ : Gk.left ⟶ G'.left), IsGrpPullback Gk G' x ψ → ∀ τ' : TorusExtension Gk,
      letI := τ'.grpB; ∀ (A : Type) [CommRing A] (g : k →+* A) (p : Over.mk (spMap g) ⟶ Gk),
        p ≫ τ'.q = 1 ↔ ∃ t : Over.mk (spMap g ≫ x) ⟶ splitTorus Z' Xc, (t ≫ u).left = p.left ≫ ψ) →
    letI := τ.addCommGroup
    ∃ e : τ.X ≃+ Xc, ∀ (A : Type) [CommRing A] (g : k →+* A) (b : Sp A ⟶ Z') (_ : spMap g ≫ x = b) (b' : Sp A ⟶ Sp L)
      (_ : spMap (g.comp (algebraMap L k)) = b') (t : Over.mk b ⟶ splitTorus Z' Xc) (t' : Over.mk b' ⟶ splitTorus (Sp L) τ.X),
      (∀ χ, charVal t' χ = charVal t (e χ)) → (t ≫ u).left ≫ Φ = (t' ≫ τ.i).left ≫ φ := by
  intro X Z' G _ G' _ ρ Φ hΦ Xc _ _ _ u _ L k _ _ _ x zL hx GK _ φ hφ τ hinj hker
  letI := τ.addCommGroup
  letI := τ.grpB
  haveI := τ.free
  haveI := τ.finite
  haveI := τ.i_hom
  have hm : Mono τ.i := ⟨fun a b hab => τ.isKernel.hom_ext hab (toUnit_unique _ _)⟩
  let s : Sp k ⟶ Sp L := spMap (algebraMap L k)
  have hπ := isGrpPullback_pullback GK s
  let ψ : ((Over.pullback s).obj GK).left ⟶ G'.left :=
    hΦ.1.lift (pullback.fst GK.hom s ≫ φ) (((Over.pullback s).obj GK).hom ≫ x) (by
      rw [Category.assoc, hφ.1.w, ← Category.assoc, hπ.1.w, Category.assoc, Category.assoc, hx])
  have hψ1 : ψ ≫ Φ = pullback.fst GK.hom s ≫ φ := hΦ.1.lift_fst _ _ _
  have hψ2 : ψ ≫ G'.hom = ((Over.pullback s).obj GK).hom ≫ x := hΦ.1.lift_snd _ _ _
  have hψ : IsGrpPullback ((Over.pullback s).obj GK) G' x ψ :=
    hΦ.cancel ((hπ.comp hφ).congr hx.symm hψ1.symm) hψ2
  obtain ⟨τ', hτ'⟩ := exists_pullback_ext s GK τ
  have hk := hker _ ψ hψ τ'
  let P : ∀ (A : Type) [CommRing A], (k →+* A) → (Multiplicative Xc →* A) → (Multiplicative τ.X →* A) → Prop :=
    fun A _ g θ θ' => ∃ (t : Over.mk (spMap g ≫ x) ⟶ splitTorus Z' Xc)
      (t' : Over.mk (spMap g ≫ s) ⟶ splitTorus (Sp L) τ.X), cv t = θ ∧ cv t' = θ' ∧
        (t ≫ u).left ≫ Φ = (t' ≫ τ.i).left ≫ φ
  obtain ⟨e, he⟩ := full (k := k) P
    (by
      intro A _ g θ
      obtain ⟨t, rfl⟩ := cv_surj (spMap g ≫ x) θ
      let p : Over.mk (spMap g) ⟶ (Over.pullback s).obj GK :=
        LiePull.pull hψ (T := Over.mk (spMap g)) (g := spMap g ≫ x) rfl (t ≫ u)
      have hp : p.left ≫ ψ = (t ≫ u).left := hψ.1.lift_fst _ _ _
      have h1 := (hk A g p).2 ⟨t, hp.symm⟩
      let p₀ : Over.mk (spMap g ≫ s) ⟶ GK := LiePull.push hπ (T := Over.mk (spMap g)) rfl p
      have hp₀ : p₀.left = p.left ≫ pullback.fst GK.hom s := rfl
      obtain ⟨t', ht'⟩ := (ker_iff τ p₀).1 ((hτ' _ p p₀ hp₀).1 h1)
      refine ⟨cv t', t, t', rfl, rfl, ?_⟩
      rw [ht', hp₀, ← hp, Category.assoc, Category.assoc, hψ1])
    (by
      rintro A _ g θ θ' θ'' ⟨t₁, t₁', h₁, rfl, e₁⟩ ⟨t₂, t₂', h₂, rfl, e₂⟩
      obtain rfl : t₁ = t₂ := cv_inj (h₁.trans h₂.symm)
      have := left_cancel hφ.1 (e₁.symm.trans e₂)
      rw [(cancel_mono τ.i).1 this])
    (by
      intro A _ g θ'
      obtain ⟨t', rfl⟩ := cv_surj (spMap g ≫ s) θ'
      let p : Over.mk (spMap g) ⟶ (Over.pullback s).obj GK :=
        LiePull.pull hπ (T := Over.mk (spMap g)) (g := spMap g ≫ s) rfl (t' ≫ τ.i)
      have hp : p.left ≫ pullback.fst GK.hom s = (t' ≫ τ.i).left := hπ.1.lift_fst _ _ _
      have h1 := (hτ' _ p (t' ≫ τ.i) hp.symm).2 ((ker_iff τ _).2 ⟨t', rfl⟩)
      obtain ⟨t, ht⟩ := (hk A g p).1 h1
      refine ⟨cv t, t, t', rfl, rfl, ?_⟩
      rw [ht, ← hp, Category.assoc, Category.assoc, hψ1])
    (by
      rintro A _ g θ θ' θ'' ⟨t₁, t₁', rfl, h₁, e₁⟩ ⟨t₂, t₂', rfl, h₂, e₂⟩
      obtain rfl : t₁' = t₂' := cv_inj (h₁.trans h₂.symm)
      have h3 : t₁ ≫ u = t₂ ≫ u := left_cancel hΦ.1 (e₁.trans e₂.symm)
      have h4 : t₁ = t₂ := (injective_iff_map_eq_one (IsMonHom.monoidHom u _)).2 (hinj A g) h3
      rw [h4])
    (by
      rintro A B _ _ g h θ θ' ⟨t, t', rfl, rfl, e⟩
      obtain ⟨r, hr, hr1⟩ := cv_nat h (b := spMap (h.comp g) ≫ x) (by rw [spMap_comp', Category.assoc]) t
      obtain ⟨r', hr', hr1'⟩ := cv_nat h (b := spMap (h.comp g) ≫ s) (by rw [spMap_comp', Category.assoc]) t'
      refine ⟨r, r', hr1, hr1', ?_⟩
      change (r.left ≫ u.left) ≫ Φ = (r'.left ≫ τ.i.left) ≫ φ
      change (t.left ≫ u.left) ≫ Φ = (t'.left ≫ τ.i.left) ≫ φ at e
      rw [hr, hr']
      simp only [Category.assoc] at e ⊢
      rw [e])
    (by
      refine ⟨1, 1, cv_one _, cv_one _, ?_⟩
      rw [MonObj.one_comp, MonObj.one_comp, LiePull.one_left hΦ, LiePull.one_left hφ]
      have : ∀ a b : Sp k ⟶ X, a = b → (1 : Over.mk a ⟶ G).left = (1 : Over.mk b ⟶ G).left := by
        rintro a b rfl; rfl
      exact this _ _ (by rw [Category.assoc, Category.assoc, hx]))
  refine ⟨e, ?_⟩
  intro A _ g b hb b' hb' t t' h
  rw [spMap_comp'] at hb'
  subst hb hb'
  obtain ⟨r, r', hr, hr', H⟩ := he A g (cv t)
  obtain rfl : r = t := cv_inj hr
  obtain rfl : r' = t' := cv_inj (hr'.trans (MonoidHom.ext fun χ => (h χ.toAdd).symm))
  exact H
end PositivityTheory.Xgn
