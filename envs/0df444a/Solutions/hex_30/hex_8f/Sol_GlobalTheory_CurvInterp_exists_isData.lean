-- Prove2me | solution 1 for GlobalTheory.CurvInterp.exists_isData
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:29:10.548589+00:00
-- url     : https://prove2.me/submissions/c5095e59-d67c-4592-a8e1-73d14aa4189f

import Mathlib
import Definitions.hex_78.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelGramPosSemidef
import Definitions.hex_08.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodReductionStatementHoldsStatement
import Definitions.hex_0f.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareFormStatementStatement
import Definitions.hex_34.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterpolationCurvatureBoundStatement
import Definitions.hex_d2.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightNormSqSmoothPosStatement
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPolydiscExistsAtStatement
import Definitions.hex_b7.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryPotentialSmoothOffDivisorStatement
import Definitions.hex_ea.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagComponentProjectionSmoothStatement
import Definitions.hex_39.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SncComponentsLocalSncStatement
import Definitions.hex_a4.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalSncPullbackSmoothStatement
import Definitions.hex_5d.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorNormPullbackComponentStatement
import Definitions.hex_d0.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncatedPotentialSmooth
import Definitions.hex_02.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MulPowLeRpow
import Definitions.hex_cd.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagRootDivisorRelation
import Definitions.hex_3a.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LetterConjugation
import Definitions.hex_20.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorBoundaryPotentialsExistStatement
import Definitions.hex_7b.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneFormBoundConnectionDifferenceStatement
import Definitions.hex_e5.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneFormBoundConnectionTransferStatement
import Definitions.hex_0e.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalModelChartFlagStatement
import Definitions.hex_95.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeLocalConjOfNotGoodStatement
import Definitions.hex_b3.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootGeneratorsGenerateAdaptedStatement
import Definitions.hex_4e.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorGeneratesChartEstimateStatement
import Definitions.hex_48.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeLocalOfGoodEmbeddingStatement
import Definitions.hex_6f.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockModelPosFrameBoundStatement
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_61.hex_a3.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_HessCEqZeroOfEventuallyEqZero
import Definitions.hex_8e.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncatedPlurisubharmonicCorrection
import Theorems.hex_20.hex_74.Thm_GlobalTheory_CurvInterp_isPosFrame_mono
import Theorems.hex_61.hex_dd.Thm_GlobalTheory_CurvInterp_IsBlockModel_mono
import Theorems.hex_5b.hex_2b.Thm_GlobalTheory_CurvInterp_contDiffOn_modelGram
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_69.hex_1c.Thm_Formalism_L2_Host_Frame_exists
import Theorems.hex_e8.hex_68.Thm_Formalism_L2_Host_HostTied_exists
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_d9.hex_97.Thm_Formalism_MainNotions_FormalGroupSystem_Pend_LowAt_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_31.hex_97.Thm_GlobalTheory_AmpleLocal_Gen_mono
import Theorems.hex_5b.hex_81.Thm_GlobalTheory_AmpleLocal_Pack_mono
import Theorems.hex_5b.hex_11.Thm_GlobalTheory_AmpleLocal_Sc_mono
import Theorems.hex_a1.hex_5e.Thm_GlobalTheory_AnArc_IsConvLine_mono
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_1c.hex_f1.Thm_GlobalTheory_ClsVal_Cmp_ReadsAlg_mono
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_ClsVal_Cmp_ValuesAlg_mono
import Theorems.hex_b0.hex_44.Thm_GlobalTheory_CommonField_DefinedOver_mono
import Theorems.hex_41.hex_99.Thm_GlobalTheory_CovTop_Deep_Good_mono
import Theorems.hex_98.hex_62.Thm_GlobalTheory_CurvInterp_isOpen_punct
import Theorems.hex_ad.hex_86.Thm_GlobalTheory_CurvInterp_modelGram_posSemidef
import Theorems.hex_53.hex_cc.Thm_GlobalTheory_CurvInterp_punct_mono
import Theorems.hex_7e.hex_f2.Thm_GlobalTheory_DiffVanish_mono
import Theorems.hex_ab.hex_3c.Thm_GlobalTheory_Ex_Mono_mono
import Theorems.hex_0a.hex_27.Thm_GlobalTheory_FamGerm_Pt1_Red_mono
import Theorems.hex_d0.hex_71.Thm_GlobalTheory_FlagBundle_Par_mono
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_c4.hex_f5.Thm_GlobalTheory_HermFrame_OneFormBound_mono
import Theorems.hex_8d.hex_8c.Thm_GlobalTheory_HermFrame_TwoFormBound_mono
import Theorems.hex_18.hex_a9.Thm_GlobalTheory_IsPshC2On_mono
import Theorems.hex_5d.hex_3d.Thm_GlobalTheory_IsSmoothBlowupSeq_mono
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_b3.hex_17.Thm_GlobalTheory_KeyPow_ClauseH_mono
import Theorems.hex_2d.hex_96.Thm_GlobalTheory_KeyPow_KeyRule_mono
import Theorems.hex_88.hex_09.Thm_GlobalTheory_LevCover_ClopenCond_and
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_7f.hex_c0.Thm_GlobalTheory_Mean4O_ObjOf_mono
import Theorems.hex_00.hex_ed.Thm_GlobalTheory_Mem_Base_RootsIn_mono
import Theorems.hex_19.hex_08.Thm_GlobalTheory_PerfectPairing_Val_exists
import Theorems.hex_92.hex_c7.Thm_GlobalTheory_PolFan_IsPolFan_mono
import Theorems.hex_bd.hex_80.Thm_GlobalTheory_PolFan_NoSelfInt_mono
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_7e.hex_62.Thm_GlobalTheory_SecRingIso_FnCorresp_exists
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_f7.hex_8d.Thm_GlobalTheory_ShFam_Hor_Mark_Marks_trans
import Theorems.hex_7f.hex_08.Thm_GlobalTheory_ShFam_MuExp_Bd_mono
import Theorems.hex_e3.hex_e2.Thm_GlobalTheory_T_block_model_pos_frame_bound
import Theorems.hex_45.hex_d4.Thm_GlobalTheory_T_one_form_bound_connection_difference
import Theorems.hex_42.hex_8a.Thm_GlobalTheory_T_one_form_bound_connection_transfer
import Theorems.hex_71.hex_c3.Thm_GlobalTheory_ThetaModelGroup_RegOn_mono
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_87.hex_74.Thm_GlobalTheory_Vanishing_VanishesTo_mono
import Theorems.hex_48.hex_b4.Thm_GlobalTheory_ZH_SecValue_ValM_exists
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_d6.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_isOpen_punct
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_58.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_mono
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono
import Theorems.hex_27.hex_fa.Thm_ReciprocityTheory_L2DbarEstimates_Y_ExponentialProfileBounds_d0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open CategoryTheory AlgebraicGeometry TopologicalSpace Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.R.FinalTheorems GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Hor GlobalTheory.CurvInterp
open scoped ComplexOrder
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CurvInterp
open Filter Topology
open scoped ContDiff
open GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation
variable {e m : ℕ}
namespace GlobalTheory.CurvInterp
theorem _root_.solution (σ : Fin m → Option (Fin e)) {ι : Type} [Fintype ι] {μ : ι → ℕ} {ρ Cμ CP : ℝ} {U : Set (Fin e → ℂ)}
    {H₀ H : ∀ τ, (Fin e → ℂ) → Matrix (Fin (μ τ)) (Fin (μ τ)) ℂ} {r : (Fin e → ℂ) → ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hU : punct σ ρ ⊆ U) (hH : IsBlockModel ρ U H) (hH₀ : ∀ τ, IsPosFrame (Metric.ball 0 ρ) (H₀ τ))
    (hr : ContDiffOn ℝ ∞ r (punct σ ρ)) (he : ∀ z ∈ punct σ ρ, Real.exp 1 ≤ r z)
    (hc : ∀ τ, PowComparable (punct σ ρ) r Cμ (H₀ τ) (H τ))
    (hg : ∀ z ∈ punct σ ρ, FormLe (fun ξ η => gradForm r z ξ η / ((r z : ℂ) ^ 2)) fun ξ η => CP * formOf (modelGram σ z) ξ η)
    (hl : ∀ z ∈ punct σ ρ, FormAbsLe (ddc (fun x => Real.log (r x)) z) CP (formOf (modelGram σ z))) :
    ∃ ρ' C : ℝ, 0 < ρ' ∧ ρ' ≤ ρ ∧ ∀ τ, IsData Cμ C C C CP (punct σ ρ') (H₀ τ) (H τ) r (modelGram σ) ∧
      IsData Cμ C C C CP (punct σ ρ') (fun z => dualRev (H₀ τ z)) (fun z => dualRev (H τ z)) r (modelGram σ) := by
  obtain ⟨ρ₁, C₁, h₁, h₁', hb⟩ := GlobalTheory.T.block_model_pos_frame_bound e m σ ι μ ρ U H hρ hU hH
  have hs := Metric.ball_subset_ball (x := (0 : Fin e → ℂ)) h₁'
  have h0 := fun τ => isPosFrame_mono (hH₀ τ) Metric.isOpen_ball hs
  have d0 := fun τ => (GlobalTheory.T.one_form_bound_connection_transfer e _ _ _ (h0 τ)).1
  have d1 := fun τ => GlobalTheory.T.one_form_bound_connection_transfer e _ _ _ (hb τ).1
  choose ρ₂ C₂ h₂ h₂' b₂ c₂ using fun τ => GlobalTheory.T.one_form_bound_connection_difference e m _ σ ρ₁ C₁ (H₀ τ) (H τ) h₁ (h0 τ) (hb τ).2.1
  choose ρ₃ C₃ h₃ h₃' b₃ c₃ using fun τ => GlobalTheory.T.one_form_bound_connection_difference e m _ σ ρ₁ C₁ _ _ h₁ (d0 τ) ((d1 τ).2.1 _ _ (hb τ).2.1)
  obtain ⟨ρ', p0, p1, p2, p3⟩ : ∃ ρ' : ℝ, 0 < ρ' ∧ ρ' ≤ ρ₁ ∧ (∀ τ, ρ' ≤ ρ₂ τ) ∧ ∀ τ, ρ' ≤ ρ₃ τ := by
    have : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s ∧ s ≤ ρ₁ ∧ (∀ τ, s ≤ ρ₂ τ) ∧ ∀ τ, s ≤ ρ₃ τ := by
      refine eventually_mem_nhdsWithin.and (Eventually.filter_mono nhdsWithin_le_nhds ?_)
      exact (eventually_le_nhds h₁).and ((eventually_all.2 fun τ => eventually_le_nhds (h₂ τ)).and
        (eventually_all.2 fun τ => eventually_le_nhds (h₃ τ)))
    exact this.exists
  obtain ⟨C, q1, q2, q3⟩ : ∃ C : ℝ, C₁ ≤ C ∧ (∀ τ, C₂ τ ≤ C) ∧ ∀ τ, C₃ τ ≤ C :=
    ((eventually_ge_atTop C₁).and ((eventually_all.2 fun τ => eventually_ge_atTop (C₂ τ)).and
      (eventually_all.2 fun τ => eventually_ge_atTop (C₃ τ)))).exists
  have s1 := punct_mono σ p1
  have s0 := punct_mono σ (p1.trans h₁')
  have sb : punct σ ρ' ⊆ Metric.ball 0 ρ₁ := fun z hz => (s1 hz).1
  have ho := isOpen_punct σ ρ'
  have hG := contDiffOn_modelGram σ ((p1.trans h₁').trans hρ1)
  refine ⟨ρ', C, p0, p1.trans h₁', fun τ => ⟨⟨isPosFrame_mono (h0 τ) ho sb, isPosFrame_mono (hb τ).1 ho s1, hr.mono s0,
    fun z hz => he z (s0 hz), hG, fun z _ => modelGram_posSemidef σ z, fun z hz => hc τ z (s0 hz),
    fun z hz => (b₂ τ).mono (q2 τ) z (punct_mono σ (p2 τ) hz), fun z hz => (hb τ).2.2.mono q1 z (s1 hz),
    fun z hz => (c₂ τ).mono (q2 τ) z (punct_mono σ (p2 τ) hz), fun z hz => hg z (s0 hz), fun z hz => hl z (s0 hz)⟩,
    ⟨isPosFrame_mono (d0 τ) ho sb, isPosFrame_mono (d1 τ).1 ho s1, hr.mono s0,
    fun z hz => he z (s0 hz), hG, fun z _ => modelGram_posSemidef σ z, fun z hz => ?_,
    fun z hz => (b₃ τ).mono (q3 τ) z (punct_mono σ (p3 τ) hz), fun z hz => ((d1 τ).2.2.1 _ _ (hb τ).2.2).mono q1 z (s1 hz),
    fun z hz => (c₃ τ).mono (q3 τ) z (punct_mono σ (p3 τ) hz), fun z hz => hg z (s0 hz), fun z hz => hl z (s0 hz)⟩⟩⟩
  have s2 := punct_mono σ h₁'
  exact (d1 τ).2.2.2 (H₀ τ) r Cμ (fun z hz => (h0 τ).posDef z hz.1) (fun z hz => (Real.exp_pos 1).trans_le (he z (s2 hz)))
    (fun z hz => hc τ z (s2 hz)) z (s1 hz)
end GlobalTheory.CurvInterp
