-- Prove2me | solution 1 for PositivityTheory.Xgn.TorusKernelSpreading.exists_univ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:00:58.059349+00:00
-- url     : https://prove2.me/submissions/45948d4e-fcf2-45f5-a483-aba380921560

import Mathlib
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_da.hex_78.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_GenericExistsUniqueOActOfIsGrpPullback
import Definitions.hex_ad.hex_a9.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_TorusKernelTrivialSpreadsOpen
import Theorems.hex_06.hex_99.Thm_PositivityTheory_Xgn_TorusKernelSpreading_unit_w
import Theorems.hex_05.hex_56.Thm_PositivityTheory_Xgn_TorusKernelSpreading_aff_snd
import Theorems.hex_a4.hex_5f.Thm_PositivityTheory_Xgn_TorusKernelSpreading_cl_id
import Theorems.hex_72.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_inv
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open scoped CategoryTheory.Obj
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.TorusKernelSpreading
namespace PositivityTheory.Xgn.TorusKernelSpreading
theorem _root_.solution {S : Scheme.{0}} (G : Over S) [GrpObj G] [IsSeparated G.hom] {X : Type} [AddCommGroup X]
    (u : splitTorus S X ⟶ G) {R : Type} [CommRing R] (w : Sp R ⟶ S) :
    ∃ (C : Type) (_ : CommRing C) (ψ : R →+* C) (t₀ : Sp C ⟶ (splitTorus S X).left),
      t₀ ≫ (splitTorus S X).hom = spMap ψ ≫ w ∧ t₀ ≫ u.left = spMap ψ ≫ w ≫ (η[G]).left ∧
      ∀ (A : Type) [CommRing A] (h : R →+* A) (t : Sp A ⟶ (splitTorus S X).left),
        t ≫ u.left = spMap h ≫ w ≫ (η[G]).left → ∃ k : C →+* A, k.comp ψ = h ∧ spMap k ≫ t₀ = t := by
  have hcl : IsClosedImmersion (η[G]).left := by
    have : IsClosedImmersion ((η[G]).left ≫ G.hom) := by
      rw [unit_w]; exact cl_id S
    exact IsClosedImmersion.of_comp _ G.hom
  have haT : IsAffineHom (splitTorus S X).hom := by
    have : IsAffine (splitTorusAff ZU X).left := inferInstanceAs (IsAffine (Spec (torusRing ZU X)))
    have : IsAffineHom (splitTorusAff ZU X).hom := inferInstance
    exact aff_snd _ _ this
  have hq : pullback.snd u.left (η[G]).left = pullback.fst u.left (η[G]).left ≫ (splitTorus S X).hom := by
    rw [← Over.w u, ← Category.assoc, pullback.condition, Category.assoc, unit_w]
    exact (Category.comp_id _).symm
  have haq : IsAffineHom (pullback.snd u.left (η[G]).left) := by rw [hq]; infer_instance
  let e : Sp R ⟶ G.left := w ≫ (η[G]).left
  have hK : IsAffine (pullback u.left e) := by
    have : IsAffine (pullback (pullback.snd u.left (η[G]).left) w) := inferInstance
    exact .of_isIso (pullbackLeftPullbackSndIso u.left (η[G]).left w).inv
  let K := pullback u.left e
  let ψ : CommRingCat.of R ⟶ Γ(K, ⊤) := Spec.preimage (K.isoSpec.inv ≫ pullback.snd u.left e)
  have hψ : spMap ψ.hom = K.isoSpec.inv ≫ pullback.snd u.left e := Spec.map_preimage _
  have hu : (K.isoSpec.inv ≫ pullback.fst u.left e) ≫ u.left = spMap ψ.hom ≫ e := by
    rw [hψ, Category.assoc, Category.assoc, pullback.condition]
  refine ⟨Γ(K, ⊤), inferInstance, ψ.hom, K.isoSpec.inv ≫ pullback.fst u.left e, ?_, hu, ?_⟩
  · rw [← Over.w u, ← Category.assoc, hu]
    simp only [e, Category.assoc, unit_w, Category.comp_id]
  · intro A _ h t ht
    let l : Sp A ⟶ K := pullback.lift t (spMap h) ht
    let k : Γ(K, ⊤) ⟶ CommRingCat.of A := Spec.preimage (l ≫ K.isoSpec.hom)
    have hk : spMap k.hom = l ≫ K.isoSpec.hom := Spec.map_preimage _
    refine ⟨k.hom, ?_, ?_⟩
    · have : ψ ≫ k = CommRingCat.ofHom h := by
        apply Spec.map_injective
        rw [Spec.map_comp]
        change spMap k.hom ≫ spMap ψ.hom = _
        rw [hk, hψ, Category.assoc, Iso.hom_inv_id_assoc]
        exact pullback.lift_snd _ _ _
      exact congrArg CommRingCat.Hom.hom this
    · rw [hk, Category.assoc, Iso.hom_inv_id_assoc]
      exact pullback.lift_fst _ _ _
end PositivityTheory.Xgn.TorusKernelSpreading
