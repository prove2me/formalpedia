-- Prove2me | solution 2 for GlobalTheory.ZM.FamilyScheme.exists_scheme_sections_fibres
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T21:12:37.89418+00:00
-- url     : https://prove2.me/submissions/28c2fe7e-02a4-40ec-80ed-4a9783661d86

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_61.hex_27.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ProjectiveRepresentationPullbackCoordinates
import Definitions.hex_5b.hex_81.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLocalMultiplicationPullbackThetaEmbeddingI
import Definitions.hex_41.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SecCoordBcScaleUnique
import Definitions.hex_ea.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SpMapCompRingHomComp
import Definitions.hex_91.hex_81.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFlatProjectiveThroughPointsGoodFibresStatement
import Definitions.hex_98.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SmoothAndGeomConnectedOfVeryDense
import Definitions.hex_0b.hex_85.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaEmbeddingSectionsBaseChangeAffineStatement
import Definitions.hex_37.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TorsionSectionCoordsThetaTimesRootsStatement
import Definitions.hex_60.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLocalMultiplicationPullbackThetaEmbeddingStatement
import Definitions.hex_9a.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EmbeddedAbelianVarietyCutOutByTorsionFormsStatement
import Definitions.hex_19.hex_13.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaCosetNonvanishingOfHasThStatement
import Definitions.hex_f4.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaSchemeSectionsGoodFibres
import Theorems.hex_6a.hex_39.Thm_GlobalTheory_ZM_FamilyScheme_secCoord_of_local
import Theorems.hex_b3.hex_9b.Thm_GlobalTheory_ZM_FamilyScheme_exists_emb
import Theorems.hex_a4.hex_8b.Thm_GlobalTheory_ZM_FamilyScheme_to_base_ext
import Theorems.hex_22.hex_fc.Thm_GlobalTheory_ZM_FamilyScheme_prop_pullback_snd
import Theorems.hex_fd.hex_45.Thm_GlobalTheory_ZM_FamilyScheme_exists_section
import Theorems.hex_9f.hex_c1.Thm_GlobalTheory_ZM_FamilyScheme_pt_unique
import Theorems.hex_13.hex_e3.Thm_GlobalTheory_ZM_FamilyScheme_span_theta
import Theorems.hex_02.hex_3d.Thm_GlobalTheory_ZM_FamilyScheme_fibre_of_unit
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_d5.hex_a4.Thm_GlobalTheory_AmpleLocal_Sc_pow
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_49.hex_74.Thm_GlobalTheory_GlobalLift_exists_section
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_5b.hex_0c.Thm_GlobalTheory_ProjSpace_ptEquiv_mk
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_f1.hex_e1.Thm_GlobalTheory_T_embeddedAbelianVariety_cutOut_by_torsionForms
import Theorems.hex_34.hex_72.Thm_GlobalTheory_T_exists_flat_projective_through_points_goodFibres
import Theorems.hex_4d.hex_a2.Thm_GlobalTheory_T_torsion_sectionCoords_theta_times_roots
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_57.hex_c1.Thm_GlobalTheory_ZM_CoordChart_spMap_comp
import Theorems.hex_4f.hex_f5.Thm_GlobalTheory_ZM_Coord_secCoord_bc_scale_unique
import Theorems.hex_7c.hex_d5.Thm_GlobalTheory_ZM_ideals_homogeneous
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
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
import Theorems.hex_d0.hex_ad.Thm_GlobalTheory_smooth_and_geomConnected_of_veryDense
import Theorems.hex_73.hex_57.Thm_GlobalTheory_torusCoord_apply
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
import Theorems.hex_43.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_H1_SectionDivision_exists_section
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
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.ProjSpace.ptEquiv_mk
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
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
noncomputable section
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZM.FamilyScheme
namespace GlobalTheory.ZM.FamilyScheme
theorem _root_.solution : Out.Laws → Out.Laws2 → ∀ (g : ℕ) (J : Type) [Finite J] (Mat : J → Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ) (κ n : ℕ), n.Prime → Odd n → ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ (o : Type) [CommRing o] (b : TBase o ((n ^ j) ^ 2)) (R : Type) [CommRing R] [IsNoetherianRing R] [IsReduced R] (β : o →+* R) (v : Ix g ((n ^ j) ^ 2) → R), VeryDense (objPrimes b Mat κ β v) → ∃ (Z : Over (Sp R)) (I : Ideal (MvPolynomial (Ix g ((n ^ j) ^ 2)) R)) (M : LB Z.left) (th : Ix g ((n ^ j) ^ 2) → M.Sec) (sc : Ix g ((n ^ j) ^ 2) → (Out.baseOver (Sp R) ⟶ Z)) (p : Ix g ((n ^ j) ^ 2) → Ix g ((n ^ j) ^ 2) → R), (ProjRep I Z.hom M th ∧ SmoothOfRelativeDimension g Z.hom ∧ GeometricallyConnected Z.hom ∧ (∀ h, SecCoord M th (sc h).left (p h))) ∧ (∀ (K : Type) [Field K] [IsAlgClosed K] (x : R →+* K) (t' : TObj g ((n ^ j) ^ 2) J b (spMap x ≫ spMap β)), t'.Shape Mat κ → t'.HasTh (𝟙 _) (fun a => x (v a)) → ∃ φ : t'.A.left ⟶ Z.left, (IsPullback φ t'.A.hom Z.hom (spMap x) ∧ (∃ σ, t'.Emb (n ^ 2) (Over.mk (𝟙 _)) σ ∧ ∀ (T : Type) [CommRing T] (y : Sp T ⟶ (Over.mk (𝟙 (Sp K)) ⊗ t'.A).left) (w : Ix g ((n ^ j) ^ 2) → T), SecCoord _ σ y w ↔ SecCoord M th (y ≫ (snd (Over.mk (𝟙 (Sp K))) t'.A).left ≫ φ) w) ∧ LBIso (lbPow t'.L ((n ^ 2) ^ 2)) (M.pull φ) ∧ ∀ h, (t'.lab h ^ n ^ j).left ≫ φ = spMap x ≫ (sc h).left)) := by
  intro l1 l2 g J _ Mat κ n hn hodd
  obtain ⟨j₀, hj₀⟩ := GlobalTheory.T.embeddedAbelianVariety_cutOut_by_torsionForms l1 l2 g J Mat κ n hn hodd
  refine ⟨max j₀ 4, fun j hj o _ b R _ _ _ β v hvd => ?_⟩
  have hj4 : 4 ≤ j := le_of_max_le_right hj
  have hdiv : (n ^ 2) ^ 2 ∣ n ^ j := by rw [← pow_mul]; exact pow_dvd_pow n hj4
  have hnd : n ∣ n ^ j := dvd_pow_self n (by omega)
  have h2 : 2 ≤ n ^ 2 := hn.two_le.trans (Nat.le_self_pow two_ne_zero n)
  haveI : NeZero ((n ^ j) ^ 2) := ⟨pow_ne_zero 2 (pow_ne_zero j hn.ne_zero)⟩
  obtain ⟨Hh, _, hh, Q, d, hcut⟩ := hj₀ j (le_of_max_le_left hj) o b
  obtain ⟨e, idx, hco⟩ := GlobalTheory.T.torsion_sectionCoords_theta_times_roots l1 l2 g (n ^ 2) (n ^ j) hodd.pow hdiv
  obtain ⟨p, hp⟩ : ∃ p : Ix g ((n ^ j) ^ 2) → Ix g ((n ^ j) ^ 2) → R,
      ∀ h a, p h a = β (b.ζ ^ e a h : oˣ) * v (idx a h) := ⟨_, fun _ _ => rfl⟩
  have hcut' : ∀ (K : Type) [Field K] [IsAlgClosed K] (β' : o →+* K) (s : Sp K ⟶ Sp o), s = spMap β' →
      ∀ (t : TObj g ((n ^ j) ^ 2) J b s) σ (p : Hh → Ix g ((n ^ j) ^ 2) → K), t.Emb (n ^ 2) (Over.mk (𝟙 _)) σ →
      (∀ h, SecCoord _ σ (lift (𝟙 (Over.mk (𝟙 (Sp K)))) (t.lab (hh h) ^ n ^ j)).left (p h)) →
      CutBy (idealOf (fst (Over.mk (𝟙 (Sp K))) t.A).left _ σ (𝟙 _)) Q d p := by
    intro K _ _ β' s hs
    subst hs
    exact hcut K β'
  have fib : ∀ (K : Type) [Field K] [IsAlgClosed K] (x : R →+* K) (t' : TObj g ((n ^ j) ^ 2) J b (spMap x ≫ spMap β)),
      t'.HasTh (𝟙 _) (fun a => x (v a)) → ∃ σ, t'.Emb (n ^ 2) (Over.mk (𝟙 _)) σ ∧
      ProjRep (idealOf (fst (Over.mk (𝟙 (Sp K))) t'.A).left _ σ (𝟙 _)) (fst (Over.mk (𝟙 (Sp K))) t'.A).left _ σ ∧
      (∀ h, SecCoord _ σ (lift (𝟙 (Over.mk (𝟙 (Sp K)))) (t'.lab h ^ n ^ j)).left (fun a => x (p h a))) ∧
      CutBy (idealOf (fst (Over.mk (𝟙 (Sp K))) t'.A).left _ σ (𝟙 _)) Q d (fun h i => x (p (hh h) i)) := by
    intro K _ _ x t' hth
    obtain ⟨σ, hE, hP⟩ := exists_emb l1 l2 t' (n ^ 2) _ hdiv h2 hth
    have hc : ∀ h, SecCoord _ σ (lift (𝟙 (Over.mk (𝟙 (Sp K)))) (t'.lab h ^ n ^ j)).left (fun a => x (p h a)) := by
      intro h
      obtain ⟨R', _, φ, hφ, hpt, hs⟩ := hco o J b (Sp K) _ t' K (x.comp β) (𝟙 _) (fun a => x (v a)) σ
        (by rw [Category.id_comp, spMap_comp]) hth (span_theta l1 l2 t' n _ hn.two_le hnd hth) hE h
        (lift (𝟙 (Over.mk (𝟙 (Sp K)))) (t'.lab h ^ n ^ j)).left
        (congrArg (fun z => (lift (𝟙 (Over.mk (𝟙 (Sp K)))) (z ^ n ^ j)).left)
          ((Category.id_comp (t'.lab h)).symm.trans (congrArg (· ≫ t'.lab h) (to_base_ext _ _))))
        (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum K)
      refine secCoord_of_local hP.1 φ hφ _ hpt ?_
      simp only [hp, map_mul x]
      exact hs
    exact ⟨σ, hE, hP, hc, hcut' K (x.comp β) _ (spMap_comp β x).symm t' σ _ hE fun h => hc (hh h)⟩
  obtain ⟨Z, M, th, hZ, hproj, hflat, -, hφ⟩ := GlobalTheory.T.exists_flat_projective_through_points_goodFibres R _ Hh (fun h => p (hh h)) Q d
    (fun K _ x I => (∀ F ∈ I, ∀ e, MvPolynomial.homogeneousComponent e F ∈ I) ∧ CutBy I Q d (fun h i => x (p (hh h) i)))
    (fun _ _ _ _ h => h) (by
      intro q f hq hf
      obtain ⟨q', ⟨K, _, _, x, t', hx, -, hth⟩, h⟩ := hvd q f hq hf
      obtain ⟨σ, -, hP, -, hc⟩ := fib K x t' hth
      exact ⟨q', ⟨K, inferInstance, x, _, hx, ideals_homogeneous.1 K _ _ _ _ _ σ _ hP.1, hc⟩, h⟩)
  have key : ∀ (K : Type) [Field K] [IsAlgClosed K] (x : R →+* K) (t' : TObj g ((n ^ j) ^ 2) J b (spMap x ≫ spMap β)),
      t'.HasTh (𝟙 _) (fun a => x (v a)) → ∃ φ : t'.A.left ⟶ Z.left, IsPullback φ t'.A.hom Z.hom (spMap x) ∧
      (∃ σ, t'.Emb (n ^ 2) (Over.mk (𝟙 _)) σ ∧ ∀ (T : Type) [CommRing T]
        (y : Sp T ⟶ (Over.mk (𝟙 (Sp K)) ⊗ t'.A).left) (w : Ix g ((n ^ j) ^ 2) → T),
        SecCoord _ σ y w ↔ SecCoord M th (y ≫ (snd (Over.mk (𝟙 (Sp K))) t'.A).left ≫ φ) w) ∧
      LBIso (lbPow t'.L ((n ^ 2) ^ 2)) (M.pull φ) ∧
      ∀ h, ((t'.lab h ^ n ^ j).left ≫ φ) ≫ Z.hom = spMap x ∧
        SecCoord M th ((t'.lab h ^ n ^ j).left ≫ φ) (fun a => x (p h a)) := by
    intro K _ _ x t' hth
    obtain ⟨σ, hE, hP, hs, hc⟩ := fib K x t' hth
    obtain ⟨φ₀, a1, a2, a3⟩ := hφ K x _ _ _ _ σ ⟨ideals_homogeneous.1 K _ _ _ _ _ σ _ hP.1, hc⟩ hP
    obtain ⟨φ, b1, b2, b3, b4⟩ := fibre_of_unit t'.A t'.L ((n ^ 2) ^ 2) _ (Nat.cast_pow (n ^ 2) 2).symm σ φ₀ a1 a2 a3
    refine ⟨φ, b1, ⟨σ, hE, b2⟩, b3, fun h => ⟨?_, b4 _ _ (hs h)⟩⟩
    rw [Category.assoc, b1.w, ← Category.assoc, Over.w]
    exact Category.id_comp _
  have hsm := GlobalTheory.smooth_and_geomConnected_of_veryDense R Z.left Z.hom g _ hvd hproj hflat (by
    rintro q ⟨K, _, _, x, t', hx, -, hth⟩
    obtain ⟨φ, h1, -⟩ := key K x t' hth
    exact ⟨K, inferInstance, x, hx,
      @prop_pullback_snd _ (smoothOfRelativeDimension_isStableUnderBaseChange g) _ _ _ _ _ _ _ _ h1 t'.dim,
      prop_pullback_snd @GeometricallyConnected h1 t'.ab.geomConnected⟩)
  have hsc : ∀ h, ∃ sc : Out.baseOver (Sp R) ⟶ Z, SecCoord M th sc.left (p h) := fun h =>
    exists_section hZ (p h) hvd (by
      rintro q ⟨K, _, _, x, t', hx, -, hth⟩
      obtain ⟨φ, -, -, -, h4⟩ := key K x t' hth
      exact ⟨K, inferInstance, x, _, hx, h4 h⟩)
  choose sc hsc using hsc
  refine ⟨Z, _, M, th, sc, p, ⟨hZ, hsm.1, hsm.2, hsc⟩, fun K _ _ x t' _ hth => ?_⟩
  obtain ⟨φ, h1, h2, h3, h4⟩ := key K x t' hth
  refine ⟨φ, h1, h2, h3, fun h => pt_unique hZ (h4 h).1 ?_ (h4 h).2
    ((Coord.secCoord_bc_scale_unique _ M _ th R _ _ hZ.1 (hsc h)).1 K x)⟩
  rw [Category.assoc, Over.w]
  exact Category.comp_id _
end GlobalTheory.ZM.FamilyScheme
