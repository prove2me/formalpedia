-- Prove2me | solution 1 for GlobalTheory.ThetaUnifWeight.theta_unif_weight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T03:12:02.336831+00:00
-- url     : https://prove2.me/submissions/680dab56-a5b1-406f-88d5-6160d693e9c1

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_44.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RatStab
import Definitions.hex_b3.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingConfigurationLeviIntegralImports
import Definitions.hex_2c.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAStabilizerThetaGlobal
import Definitions.hex_83.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzOrbitDecay
import Definitions.hex_9c.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SoDecayOfUnif
import Definitions.hex_88.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFamilyBoundedUniformly
import Theorems.hex_c9.hex_1c.Thm_GlobalTheory_ThetaUnifWeight_exists_decomp_linear
import Theorems.hex_73.hex_f1.Thm_GlobalTheory_ThetaUnifWeight_slice_mem_finPart
import Theorems.hex_9d.hex_c8.Thm_Formalism_BasicNotions_D7_NodeGap_mono
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_6d.hex_e4.Thm_Formalism_L2_Col_ZSubHasBlocks_mono
import Theorems.hex_54.hex_a6.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_good
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_d9.hex_97.Thm_Formalism_MainNotions_FormalGroupSystem_Pend_LowAt_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil
import Theorems.hex_0c.hex_6e.Thm_GlobalTheory_AdelicCoordSupport_hasCompactSupport_finprod
import Theorems.hex_3a.hex_47.Thm_GlobalTheory_AdelicHaarPure_finPart
import Theorems.hex_31.hex_97.Thm_GlobalTheory_AmpleLocal_Gen_mono
import Theorems.hex_5b.hex_81.Thm_GlobalTheory_AmpleLocal_Pack_mono
import Theorems.hex_5b.hex_11.Thm_GlobalTheory_AmpleLocal_Sc_mono
import Theorems.hex_1e.hex_60.Thm_GlobalTheory_BigNZ_Fam_std
import Theorems.hex_4b.hex_cf.Thm_GlobalTheory_Chamber_IsOrth_mono
import Theorems.hex_c4.hex_fd.Thm_GlobalTheory_Chamber_IsPar_mono
import Theorems.hex_4a.hex_68.Thm_GlobalTheory_Cont_IsMerExt_mono
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_5c.hex_8b.Thm_GlobalTheory_DiffDecay_bounded_of_weak
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_11.hex_33.Thm_GlobalTheory_DoubleCosetComm_InDC_theta
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_GKModule_IsAdmissibleSub_mono
import Theorems.hex_f7.hex_18.Thm_GlobalTheory_Grow_ModGrowthExp_mono
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_b6.hex_55.Thm_GlobalTheory_HilbertRecip_Over_mono
import Theorems.hex_21.hex_0d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ShiftMapsUpDown_IsVacuum_mono
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_45.hex_6d.Thm_GlobalTheory_LeviIso_IsFrame_sum_mul
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_7e.hex_56.Thm_GlobalTheory_PairingLevels_Rep_theta
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_0f.hex_fb.Thm_GlobalTheory_RatWeilOp_IsOp_theta
import Theorems.hex_61.hex_a1.Thm_GlobalTheory_RealWeil_Sm_good
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_57.hex_13.Thm_GlobalTheory_T_exists_admissibleForm_adelicThetaSum
import Theorems.hex_31.hex_12.Thm_GlobalTheory_ThKSoDecay_soDecayUnif
import Theorems.hex_89.hex_f5.Thm_GlobalTheory_ThKSoSpan_one_le_ht
import Theorems.hex_7c.hex_ba.Thm_GlobalTheory_ThK_Adapt_slice_mem_SB
import Theorems.hex_35.hex_25.Thm_GlobalTheory_ThetaDenom_IsMulInt_mono
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_08.hex_d0.Thm_GlobalTheory_WeilM_IsUWeilPair_isUSplitting
import Theorems.hex_cd.hex_a2.Thm_GlobalTheory_WeilM_isLocallyConstant_finprod_evalV
import Theorems.hex_58.hex_29.Thm_GlobalTheory_XTermDecay_slice_mem_SB
import Theorems.hex_8d.hex_09.Thm_PI_VolStabS_IsAdmS_adm
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open GlobalTheory.ConeSmallUnf
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.ThetaUnifWeight
open GlobalTheory.HeisSchA GlobalTheory.XTermDecay GlobalTheory.DiffDecay GlobalTheory.ThKSoDecay
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.ThetaUnifWeight
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (n d : ℕ) (X : Spc F E n) (W : Spc F E d)
    (M : Model σ X W) (χX χW : Chr F E) (om : Rep σ X W) (r s r' s' : ℕ), IsPair B M χX χW om r s r' s' →
    ∀ (T : Type) (Ψ : T → Fn F n d), (∀ t, Ψ t ∈ M.So B.ψ B.τ₁) →
    (∀ l ∈ (adeleClass F).adm (Fin n × Fin d), ∃ C : ℝ, ∀ t, ‖l (Ψ t)‖ ≤ C) →
    ∃ k : ℕ, ∀ w : T → ℝ, (∀ t, 0 ≤ w t) → (∀ l ∈ (adeleClass F).adm (Fin n × Fin d), ∃ C : ℝ, ∀ t, w t * ‖l (Ψ t)‖ ≤ C) →
      ∃ C : ℝ, ∀ t g h, w t * ‖theta om (Ψ t) g h‖ ≤ C * (ht h : ℝ) ^ k := by
  intro hP F E _ _ _ _ _ σ B n d X W M χX χW om r s r' s' hPair T Ψ hΨ hb
  have hS := hPair.weil.isUSplitting
  obtain ⟨l, -, hlt⟩ := GlobalTheory.T.exists_admissibleForm_adelicThetaSum F (Fin n × Fin d)
  have hsch : M.So B.ψ B.τ₁ ≤ schA F (Fin n × Fin d) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨f, φ, h1, h2, -, rfl⟩
    have h3 := (h2.and hPair.good.std).mono fun w hw => hw.1.trans hw.2
    exact Submodule.subset_span ⟨f, _, ⟨isLocallyConstant_finprod_evalV φ h1 h3,
      GlobalTheory.AdelicCoordSupport.hasCompactSupport_finprod φ h1 h3⟩, rfl⟩
  have hlin : ∀ Ψ ∈ schA F (Fin n × Fin d), ∀ g h, theta om Ψ g h = l (om (g, h) Ψ) :=
    fun Ψ hΨ g h => (hlt _ (hS.pres _ _ hΨ)).symm
  obtain ⟨m, φ, A, hφ, hdec, hA⟩ := exists_decomp_linear Ψ (fun t => hsch (hΨ t)) hb (SB _ ⊓ finPart (M.So B.ψ B.τ₁))
    fun t y => ⟨slice_mem_SB y _ (hsch (hΨ t)), slice_mem_finPart M y _ (hΨ t)⟩
  choose C k hC using fun j => soDecayUnif hP F E σ B n d X W M χX χW om r s r' s' hPair (φ j) (hφ j).1 (hφ j).2 0
  refine ⟨Finset.univ.sup k, fun w hw hwb => ?_⟩
  have hsem : ∀ j, ∃ D : ℝ, ∀ t, w t * semK (Fin n × Fin d) (k j) (A j (Ψ t)) ≤ D := fun j => by
    obtain ⟨D, hD⟩ := bounded_of_weak (fun t => (w t : ℂ) • A j (Ψ t)) (fun l' => by
      obtain ⟨D, hD⟩ := hwb _ (hA j l')
      refine ⟨D, fun t => ?_⟩
      rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (hw t)]
      exact hD t) (semK (Fin n × Fin d) (k j))
      (Seminorm.continuous_finsetSup fun i _ => (schwartz_withSeminorms ℂ _ ℂ).continuous_seminorm i)
    refine ⟨D, fun t => ?_⟩
    have := hD t
    rwa [map_smul_eq_mul, Complex.norm_real, Real.norm_of_nonneg (hw t)] at this
  choose D hD using hsem
  refine ⟨∑ j, |C j| * |D j|, fun t g h => ?_⟩
  have hh := GlobalTheory.ThKSoSpan.one_le_ht h
  have e : theta om (Ψ t) g h = ∑ j, theta om (pureA F (A j (Ψ t)) (φ j)) g h := by
    rw [hlin _ (hsch (hΨ t))]
    conv_lhs => rw [hdec t]
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ => (hlin _ (hsch ((hφ j).2 _)) g h).symm
  rw [e, Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (hw t)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have h1 := hC j (A j (Ψ t)) g h
  rw [pow_zero, mul_one] at h1
  have h0 : 0 ≤ semK (Fin n × Fin d) (k j) (A j (Ψ t)) := apply_nonneg _ _
  have hk : (ht h : ℝ) ^ k j ≤ (ht h : ℝ) ^ Finset.univ.sup k := pow_le_pow_right₀ hh (Finset.le_sup (Finset.mem_univ j))
  have hwt := hw t
  calc _ ≤ w t * (|C j| * semK (Fin n × Fin d) (k j) (A j (Ψ t)) * (ht h : ℝ) ^ k j) := by
        refine mul_le_mul_of_nonneg_left (h1.trans ?_) hwt
        gcongr
        exact le_abs_self _
    _ = |C j| * (w t * semK (Fin n × Fin d) (k j) (A j (Ψ t))) * (ht h : ℝ) ^ k j := by ring
    _ ≤ _ := by
        gcongr
        exact (hD j t).trans (le_abs_self _)
end GlobalTheory.ThetaUnifWeight
