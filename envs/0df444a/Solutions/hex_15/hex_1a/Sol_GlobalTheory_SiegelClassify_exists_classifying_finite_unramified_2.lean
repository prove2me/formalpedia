-- Prove2me | solution 2 for GlobalTheory.SiegelClassify.exists_classifying_finite_unramified
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T01:21:08.811572+00:00
-- url     : https://prove2.me/submissions/6e65151a-6c04-439b-a7f0-21518c724623

import Mathlib
import Definitions.hex_e3.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsSeparatedOfIsQProjOver
import Definitions.hex_16.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelPrePullbackPrincipalRingChangeStatement
import Definitions.hex_c8.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelPullbackIdCompCancelStatement
import Definitions.hex_87.hex_af.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SymplecticDatumTorsionLevelExtStatement
import Definitions.hex_c7.hex_24.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SymplecticDatumTorsionLevelStatement
import Definitions.hex_34.hex_65.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SymplecticFormBasisChangeStatement
import Definitions.hex_a8.hex_87.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelStructurePullbackStatement
import Definitions.hex_c8.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelPullbackIdCompCancelStatement
import Definitions.hex_af.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaLevelAbelianSchemePullbackStatement
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_bf.hex_91.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsClassifyingFiniteUnramified
import Theorems.hex_d2.hex_bb.Thm_GlobalTheory_SiegelClassify_spMap_spMap
import Theorems.hex_8b.hex_4f.Thm_GlobalTheory_SiegelClassify_isReduced_pullback_localization
import Theorems.hex_56.hex_a5.Thm_GlobalTheory_SiegelClassify_dense_generic
import Theorems.hex_7d.hex_bb.Thm_GlobalTheory_SiegelClassify_exists_localization
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_81.hex_4b.Thm_GlobalTheory_AbLaw_SecOnR_flat
import Theorems.hex_71.hex_f6.Thm_GlobalTheory_AbLaw_SecOn_flat
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_03.hex_77.Thm_GlobalTheory_Descent_flat
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_f0.hex_d0.Thm_GlobalTheory_FinEt_IsSplitOfRank_of_isPullback
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_89.hex_11.Thm_GlobalTheory_GaloisDescent_contract_smul
import Theorems.hex_c2.hex_b8.Thm_GlobalTheory_GaloisDescent_mem_rationalPart
import Theorems.hex_55.hex_0e.Thm_GlobalTheory_GaloisDescent_quotientEquivOfMapEq_tmul
import Theorems.hex_42.hex_a7.Thm_GlobalTheory_GaloisDescent_rationalPart_baseChange
import Theorems.hex_47.hex_c7.Thm_GlobalTheory_GaloisDescent_twist_id
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_1c.hex_e9.Thm_GlobalTheory_LevelTwist_twist_ev
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_3a.hex_45.Thm_GlobalTheory_Retract_flat
import Theorems.hex_cf.hex_87.Thm_GlobalTheory_Serre_IsTensor_flat
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_0f.hex_6e.Thm_GlobalTheory_T_exists_thetaLevelAbelianScheme_pullback
import Theorems.hex_e7.hex_8d.Thm_GlobalTheory_T_siegelPre_pullback_principal_ringChange
import Theorems.hex_48.hex_d5.Thm_GlobalTheory_T_siegelPullback_id_comp_cancel
import Theorems.hex_79.hex_9c.Thm_GlobalTheory_T_siegel_structure_pullback
import Theorems.hex_0a.hex_ec.Thm_GlobalTheory_T_symplectic_datum_torsion_level
import Theorems.hex_74.hex_ac.Thm_GlobalTheory_T_symplectic_datum_torsion_level_ext
import Theorems.hex_bf.hex_75.Thm_GlobalTheory_T_symplectic_form_basis_change
import Theorems.hex_1d.hex_be.Thm_GlobalTheory_T_thetaLevelPullback_id_comp_cancel
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_7f.hex_a6.Thm_GlobalTheory_laurentEval_single
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_73.hex_57.Thm_GlobalTheory_torusCoord_apply
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.GaloisDescent.contract_smul
attribute [local simp] GlobalTheory.GaloisDescent.mem_rationalPart
attribute [local simp] GlobalTheory.GaloisDescent.quotientEquivOfMapEq_tmul
attribute [local simp] GlobalTheory.GaloisDescent.rationalPart_baseChange
attribute [local simp] GlobalTheory.GaloisDescent.twist_id
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.LevelTwist.twist_ev
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.laurentEval_single
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.torusCoord_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
open GlobalTheory GlobalTheory.SiegelClassify
namespace GlobalTheory.SiegelClassify
theorem _root_.solution : Out.Laws → Out.Laws2 → (∀ (S : Scheme.{0}) (P : Out.PolAV S) (M : LB P.A.left), M.IsLB → ∃ t : LB.Gen (Theta P.A M), t.IsGen) → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (g : ℕ) (J : Type) [Finite J] (a : J → 𝓞 E) (w w' : J) (bas : (Fin (2 * g) → ℤ) ≃ₗ[ℤ] D.La), 1 ≤ D.p + D.q → IsSympBasis D bas → a w = H.w0 → a w' = H.bar H.w0 → Subring.closure (Set.range a) = ⊤ → ∀ (k : ℕ) (o : Type) [CommRing o] (b : TBase o k) (em : o →+* ℂ) (ρ : o), Odd k → 3 ≤ k → (∃ N' : ℕ, k = N' ^ 2) → em ρ = H.rt0 → em (b.ζ : o) = zeta k → ArBase em → ∀ (X : Scheme.{0}) (s : X ⟶ Sp o) (t : TObj g k J b s) (τ : SAB H X), PELRep D a bas ρ t → IsPEL D a bas ρ t τ → ∀ (p : ℕ) (Ag : SiegelFamily g p k), p.Prime → k.Coprime p → SRep Ag → ∀ (bas' : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] D.La), (∀ x y, D.EF (bas' x) (bas' y) = omegaStd x y) → ∀ (O : Type) [CommRing O] (i : O →+* ℂ) (z : ZP p k →+* O) (bb : o →+* O), Function.Injective i → GlobalTheory.Models.IsInc (ZP p k).subtype i z → GlobalTheory.Models.IsInc em i bb → ∀ (T : Scheme.{0}) (sT : T ⟶ Sp O) (f : T ⟶ X), IsPullback f sT s (spMap bb) → ∀ (tT : TObj g k J b (sT ≫ spMap bb)), TMap tT t f → ∃ (c : SiegPre g k (zetaZP p k) (sT ≫ spMap z)) (u : T ⟶ pullback Ag.s (spMap z)), TSieg bas bas' tT c ∧ u ≫ pullback.snd _ _ = sT ∧ SiegPB c Ag.univ (u ≫ pullback.fst _ _) ∧ IsFinite u ∧ FormallyUnramified u := by
  intro hL hL2 hTh E _ _ _ H D g J _ a w w' bas hpq hbas hw hw' ha k o _ b em ρ hodd h3 hsq hρ hζ hem X s t τ hrep hpel
    p Ag hp hkp hS bas' hbas' O _ i z bb hi hz hb T sT f hf tT htT
  obtain ⟨hded, hft, heminj⟩ := id hem
  obtain ⟨M, i₀, z₀, hi₀, hz₀, hb₀, hfac⟩ := exists_localization p k hp em heminj (b.ζ : o) hζ
  obtain ⟨ga, hgb, hgz⟩ := hfac O i z bb hi hz hb
  have hdom : IsDomain (Localization M) := hi₀.isDomain i₀
  have hnoeth : IsNoetherianRing (Localization M) := IsLocalization.isNoetherianRing M _ inferInstance
  have hz₀inj : Function.Injective z₀ := fun x y h => Subtype.ext ((hz₀ x).symm.trans ((congrArg i₀ h).trans (hz₀ y)))
  have := hrep.red
  have := hrep.flat
  have hred := isReduced_pullback_localization (O := Localization M) M s
  have hf₀ := IsPullback.of_hasPullback s (spMap (algebraMap o (Localization M)))
  generalize hT₀ : pullback.fst s (spMap (algebraMap o (Localization M))) = f₀ at hf₀
  generalize hs₀ : pullback.snd s (spMap (algebraMap o (Localization M))) = s₀ at hf₀
  clear hT₀ hs₀
  generalize pullback s (spMap (algebraMap o (Localization M))) = T₀ at hred f₀ s₀ hf₀
  have hflat : Flat s₀ := MorphismProperty.of_isPullback (P := @Flat) hf₀ inferInstance
  obtain ⟨t₀, ht₀⟩ := GlobalTheory.T.exists_thetaLevelAbelianScheme_pullback o g k J b X T₀ s (s₀ ≫ spMap (algebraMap o (Localization M))) f₀ t hf₀.w
  have hζ₀ : algebraMap o (Localization M) (b.ζ : o) = z₀ (zetaZP p k) := hi₀ (by rw [hb₀, hz₀, hζ]; rfl)
  obtain ⟨c₀, hc₀, hts₀⟩ := GlobalTheory.T.symplectic_form_basis_change hL hL2 hTh g k J D.La (fun x y => D.EF x y) bas bas' (by simp) (by simp) hbas hbas'
    o (ZP p k) b (zetaZP p k) T₀ _ (s₀ ≫ spMap z₀) t₀ (by omega) (by
      intro K _ x β β' h h'
      obtain ⟨δ, hδ⟩ := Spec.map_surjective (x ≫ s₀)
      have hδ' : x ≫ s₀ = spMap δ.hom := hδ.symm
      rw [← Category.assoc, hδ', spMap_spMap] at h h'
      have e := congrArg CommRingCat.Hom.hom (Spec.map_injective h)
      have e' := congrArg CommRingCat.Hom.hom (Spec.map_injective h')
      simp only [CommRingCat.hom_ofHom] at e e'
      rw [← e, ← e', RingHom.comp_apply, RingHom.comp_apply, hζ₀])
  obtain ⟨v₀, hv₀, hpb₀⟩ := hS.2 T₀ _ c₀ hred (dense_generic z₀ hz₀inj s₀) hc₀
  let u₀ : T₀ ⟶ pullback Ag.s (spMap z₀) := pullback.lift v₀ s₀ hv₀
  have hu₁ : u₀ ≫ pullback.fst _ _ = v₀ := pullback.lift_fst _ _ _
  have hu₂ : u₀ ≫ pullback.snd _ _ = s₀ := pullback.lift_snd _ _ _
  have hprop := GlobalTheory.T.symplectic_datum_torsion_level_ext hL hL2 hTh E H D g J a w w' bas hpq hbas hw hw' ha k o b em ρ hodd h3 hsq hρ hζ hem X s t τ
    hrep hpel p Ag hp hkp hS bas' hbas' _ i₀ z₀ _ hi₀ hz₀ hb₀ hnoeth T₀ s₀ f₀ hf₀ t₀ c₀ u₀ ht₀ hts₀ hu₂ (hu₁ ▸ hpb₀)
  have hqf := (GlobalTheory.T.symplectic_datum_torsion_level hL hL2 hTh E H D g J a w w' bas hpq hbas hw hw' ha k o b em ρ hodd h3 hsq hρ hζ hem X s t τ
    hrep hpel p Ag hp hkp hS bas' hbas' _ i₀ z₀ _ hi₀ hz₀ hb₀ T₀ s₀ f₀ hf₀ t₀ c₀ u₀ ht₀ hts₀ hu₂ (hu₁ ▸ hpb₀)).2
  have hfin : IsFinite u₀ := IsFinite.of_isProper_of_locallyQuasiFinite u₀
  have eb : spMap ga ≫ spMap (algebraMap o (Localization M)) = spMap bb := by rw [spMap_spMap, hgb]
  have ez : spMap ga ≫ spMap z₀ = spMap z := by rw [spMap_spMap, hgz]
  let r : T ⟶ T₀ := hf₀.lift f (sT ≫ spMap ga) (by rw [Category.assoc, eb, hf.w])
  have hr₁ : r ≫ f₀ = f := hf₀.lift_fst _ _ _
  have hr₂ : r ≫ s₀ = sT ≫ spMap ga := hf₀.lift_snd _ _ _
  have hr : IsPullback r sT s₀ (spMap ga) := IsPullback.of_right (by rw [hr₁, eb]; exact hf) hr₂ hf₀
  have htr : TMap tT t₀ r := ((GlobalTheory.T.thetaLevelPullback_id_comp_cancel o g k J b X T₀ T _ _ _ t t₀ tT).2 f₀ r ht₀).2 (hr₁ ▸ htT)
  have hrz : r ≫ s₀ ≫ spMap z₀ = sT ≫ spMap z := by rw [← Category.assoc, hr₂, Category.assoc, ez]
  obtain ⟨c, hc⟩ := (GlobalTheory.T.siegelPre_pullback_principal_ringChange g k (ZP p k) (ZP p k) (zetaZP p k) (zetaZP p k) (RingHom.id _) T₀ T (s₀ ≫ spMap z₀)
    (sT ≫ spMap z) r rfl (by rw [hrz, Category.assoc, spMap_spMap, RingHom.comp_id])).1 c₀
  have hts : TSieg bas bas' tT c := (GlobalTheory.T.siegel_structure_pullback g k J D.La bas bas' o _ b _ T₀ T _ _ _ _ t₀ c₀ tT c r hts₀ htr).1 hc
  let u : T ⟶ pullback Ag.s (spMap z) := pullback.lift (r ≫ v₀) sT (by rw [Category.assoc, hv₀, hrz])
  have hv₁ : u ≫ pullback.fst _ _ = r ≫ v₀ := pullback.lift_fst _ _ _
  have hv₂ : u ≫ pullback.snd _ _ = sT := pullback.lift_snd _ _ _
  have hpb : SiegPB c Ag.univ (u ≫ pullback.fst _ _) :=
    hv₁ ▸ ((GlobalTheory.T.siegelPullback_id_comp_cancel g k _ _ _ _ _ _ _ _ _ _ _ _ Ag.univ c₀ c v₀ r).2 hpb₀).1 hc
  let q : pullback Ag.s (spMap z) ⟶ pullback Ag.s (spMap z₀) :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ spMap ga) (by rw [Category.assoc, ez, pullback.condition])
  have hq₁ : q ≫ pullback.fst _ _ = pullback.fst _ _ := pullback.lift_fst _ _ _
  have hq₂ : q ≫ pullback.snd _ _ = pullback.snd _ _ ≫ spMap ga := pullback.lift_snd _ _ _
  have hq : IsPullback q (pullback.snd _ _) (pullback.snd _ _) (spMap ga) :=
    IsPullback.of_right (by rw [hq₁, ez]; exact IsPullback.of_hasPullback _ _) hq₂ (IsPullback.of_hasPullback _ _)
  have huq : r ≫ u₀ = u ≫ q := by
    apply pullback.hom_ext
    · rw [Category.assoc, hu₁, Category.assoc, hq₁, hv₁]
    · rw [Category.assoc, hu₂, Category.assoc, hq₂, ← Category.assoc, hv₂, hr₂]
  have hu : IsPullback r u u₀ q := IsPullback.of_bot (by rw [hv₂, hu₂]; exact hr) huq hq
  exact ⟨c, u, hts, hv₂, hpb, MorphismProperty.of_isPullback (P := @IsFinite) hu hfin,
    (GlobalTheory.T.symplectic_datum_torsion_level hL hL2 hTh E H D g J a w w' bas hpq hbas hw hw' ha k o b em ρ hodd h3 hsq hρ hζ hem X s t τ
      hrep hpel p Ag hp hkp hS bas' hbas' O i z bb hi hz hb T sT f hf tT c u htT hts hv₂ hpb).1⟩
end GlobalTheory.SiegelClassify
