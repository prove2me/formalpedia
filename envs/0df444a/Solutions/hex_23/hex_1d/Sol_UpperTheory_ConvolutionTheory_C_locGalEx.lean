-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.C.locGalEx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T03:54:30.885703+00:00
-- url     : https://prove2.me/submissions/252ef120-1282-4f34-9458-6c5207dc09c1

import Definitions.hex_f7.hex_f8.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_TwistFactor
import Definitions.hex_1f.hex_9b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_OccursBasics
import Definitions.hex_ab.hex_50.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_ArchBasic
import Definitions.hex_ac.hex_19.Def_Development_AutomorphicArithmetic_AdelicQuotients_AdeleGaloisActionBaseChangeCompat
import Definitions.hex_9b.hex_52.Def_Development_AutomorphicArithmetic_AdelicQuotients_CentralSectionBaseChange
import Definitions.hex_c9.hex_b8.Def_Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_CharacterColumnKernelsOfBlockChiCOfBlockChiOne
import Definitions.hex_1e.hex_40.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_TwUnitary
import Definitions.hex_c7.hex_2c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_LocEmb
import Definitions.hex_55.hex_29.Def_Development_WeilBound_NonsplitUniqueness_Places
import Definitions.hex_8f.hex_f3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_LocGalEx
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_b4.hex_e9.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_right
import Theorems.hex_5e.hex_6f.Thm_Formalism_FourierDecayAlt_P_LEx1_L1
import Theorems.hex_ff.hex_81.Thm_Formalism_FourierDecayAlt_P_LEx2_L1
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_25.hex_f1.Thm_Formalism_HermitianLattices_Ext_L3_BallB_IsStep_change
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_92.hex_60.Thm_Formalism_InvariantFactorPaths_L4_eW_apply
import Theorems.hex_6e.hex_55.Thm_Formalism_L2_Col_BasePi_over_unique
import Theorems.hex_9b.hex_c8.Thm_Formalism_L2_Col_CoefPk_finrank_pos
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_a5.hex_e7.Thm_Formalism_L2_GlobalTheoryTheory_FamCol_ColFacts_elim
import Theorems.hex_c1.hex_b7.Thm_Formalism_L2_GlobalTheoryTheory_FamCol_SameNumbers_symm
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_f9.hex_6c.Thm_Formalism_L2_NT_IsTeich_injective
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_7a.hex_0d.Thm_Formalism_L2_SG_Pf_FinLeviPf_SA_symm
import Theorems.hex_5b.hex_c2.Thm_Formalism_L2_SG_Pf_GoodS_finrank_pos
import Theorems.hex_1c.hex_d6.Thm_Formalism_L2_SG_Pf_OrthogonalProjections_FP_injective
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_bc.hex_a9.Thm_Formalism_L2_Th1_A_Plus_map_inv
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_4e.hex_d4.Thm_Formalism_L2_Th1_H_IsQuadFn_right
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_90.hex_36.Thm_Formalism_LFunctionChainParameters_ThickSetMeanBounds_SZ_T4
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_d7.hex_35.Thm_Formalism_MainNotions_DIV_Ev_le
import Theorems.hex_7a.hex_a6.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_symm
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_94.hex_24.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_ext
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_6a.hex_67.Thm_Formalism_NG_character_column_kernels_of_block_chi_c_of_block_chi_one
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_a7.hex_f9.Thm_GlobalTheory_ConjPairLoc_gl_ext
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_63.hex_70.Thm_GlobalTheory_CuspRep_LocSph_gl_ext
import Theorems.hex_81.hex_49.Thm_GlobalTheory_CuspRep_LocUniq_gl_ext
import Theorems.hex_a2.hex_a7.Thm_GlobalTheory_EllipticCM_IsAnalyticIso_ext
import Theorems.hex_8e.hex_68.Thm_GlobalTheory_EndCalc_Rep_cmp
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_Fc_RowL_elim
import Theorems.hex_aa.hex_3a.Thm_GlobalTheory_Fc_Row_elim
import Theorems.hex_29.hex_a5.Thm_GlobalTheory_FieldPull_Exact_over
import Theorems.hex_32.hex_9d.Thm_GlobalTheory_FlagBundle_Mat_map_inv
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_df.hex_42.Thm_GlobalTheory_FlagBundle_Mat_map_one
import Theorems.hex_8f.hex_e2.Thm_GlobalTheory_FlagTan_KSIso_injective
import Theorems.hex_f1.hex_f2.Thm_GlobalTheory_Forms_IsBalanced_right
import Theorems.hex_f4.hex_c1.Thm_GlobalTheory_FrameCmp_Bas_cmp
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_04.hex_1f.Thm_GlobalTheory_GeoGraft_Keeps_symm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_9f.hex_d3.Thm_GlobalTheory_HolHom_IsDerivAt_over
import Theorems.hex_ad.hex_16.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BlockSumMultiplicities_SecondTwistCrystallineSmall_le
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_65.hex_45.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TameGeneratorWindow_TameDistinct_injective
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_8b.hex_e9.Thm_GlobalTheory_Mem_Db_CoreB_over
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_47.hex_a9.Thm_GlobalTheory_RowPar_LocWIndep_at
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_23.hex_7e.Thm_GlobalTheory_SecRingIso_Corresp_over
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_1f.hex_71.Thm_GlobalTheory_SeriesTie_Faithful_injective
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_7b.hex_64.Thm_GlobalTheory_UT_CoefVal_HV_cmp
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_70.hex_c1.Thm_GlobalTheory_UnitarySplit_gl_ext
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_01.hex_d4.Thm_GlobalTheory_ZH_CrdIso_rr
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_b0.hex_4c.Thm_GlobalTheory_ZJ_TestNorm_IsLift_over
import Theorems.hex_c5.hex_02.Thm_GlobalTheory_ZM_RepBC_rr
import Theorems.hex_f3.hex_be.Thm_GroundTheory_Automorphic_AutomorphicForm_prodEquiv_finEmb
import Theorems.hex_f2.hex_aa.Thm_GroundTheory_Automorphic_CuspidalProjection_IsProperHom_map_zero
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_6a.hex_f2.Thm_P2M_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_h__d2ef8bc85e9d
import Theorems.hex_26.hex_53.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_symm_8d5f0ee26747
import Theorems.hex_57.hex_6e.Thm_P2M_GlobalTheory_Grow_ModGrowth__right_4ead7db9ff11
import Theorems.hex_88.hex_4b.Thm_PI_LocMassTypW_SD_ext
import Theorems.hex_94.hex_d6.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_SD_ext
import Theorems.hex_6c.hex_e2.Thm_PI_VolStabSW_HasDens_le
import Theorems.hex_a4.hex_0e.Thm_PI_VolStabS_HasDens_le
import Theorems.hex_0f.hex_8d.Thm_PI_VolStabW_HasDens_le
import Theorems.hex_bc.hex_15.Thm_PositivityTheory_tft_PlacesPf_unique_of_not_split
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_2a.hex_89.Thm_UpperTheory_ConvolutionTheory_C_occursBasics
import Theorems.hex_90.hex_53.Thm_UpperTheory_ConvolutionTheory_C_twistUnitary
import Theorems.hex_b4.hex_6c.Thm_UpperTheory_ConvolutionTheory_Dp_twUnitary
import Theorems.hex_fd.hex_2d.Thm_UpperTheory_ConvolutionTheory_G_character_column_kernels_of_block_chi_c_of_block_chi_one
import Theorems.hex_6a.hex_62.Thm_UpperTheory_ConvolutionTheory_Tf_locEmb
import Theorems.hex_af.hex_b4.Thm_UpperTheory_V_Af_GlobalFixedVectors_gl_ext
import Theorems.hex_d7.hex_c5.Thm_UpperTheory_V_Lev_Cmp_right
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b
import Theorems.hex_9e.hex_b3.Thm_UpperTheory_adele_galois_action_baseChange_compat
import Theorems.hex_58.hex_6e.Thm_UpperTheory_centralSection_baseChange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open MeasureTheory NumberField IsDedekindDomain Filter GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.CuspidalSpectrum GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets GlobalTheory.PRep Formalism.BasicNotions GlobalTheory.CuspRep GlobalTheory.SmGL PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Geo GroundTheory.Global GroundTheory.Global.SemiLocal UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.L1 UpperTheory.ConvolutionTheory.C
open scoped TensorProduct
open GroundTheory.Global.AdeleBaseChange
noncomputable section
section SlopeTestRemainingChoices
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
private theorem gal_central (σ : E ≃ₐ[F] E) (n : ℕ) (t : {r : ℝ // 0 < r}) :
    mapGL n (galAd σ) (centralSection E n t) = centralSection E n t := by
  have hd : 0 < Module.finrank F E := Module.finrank_pos
  let s : {r : ℝ // 0 < r} := ⟨t.1 ^ (((Module.finrank F E : ℕ) : ℝ)⁻¹), Real.rpow_pos_of_pos t.2 _⟩
  have hs : s ^ Module.finrank F E = t := by
    apply Subtype.ext
    change (t.1 ^ (((Module.finrank F E : ℕ) : ℝ)⁻¹)) ^ Module.finrank F E = t.1
    exact Real.rpow_inv_natCast_pow t.2.le hd.ne'
  rw [← hs, ← UpperTheory.centralSection_baseChange F E n s]
  exact (UpperTheory.adele_galois_action_baseChange_compat F E σ n).2.2.2.2.1 _
private theorem gal_module [IsGalois F E] (σ : E ≃ₐ[F] E) (hσ : σ = 1 ∨ ∀ τ, τ ∈ Subgroup.zpowers σ) (n : ℕ)
    (g : AdelicGLn.AdelicGL E n) : detModule E n (mapGL n (galAd σ) g) = detModule E n g := by
  rcases hσ with rfl | hσ
  · have : mapGL n (galAd (1 : E ≃ₐ[F] E)) g = g :=
      Units.ext (Matrix.ext fun a b => galOf_one' (adeleTensorEquiv F E) _)
    rw [this]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : Subsingleton (AdelicGLn.AdelicGL E 0) :=
      ⟨fun x y => Units.ext (Subsingleton.elim _ _)⟩
    rw [Subsingleton.elim (mapGL 0 (galAd σ) g) g]
  · exact (UpperTheory.ConvolutionTheory.G.character_column_kernels_of_block_chi_c_of_block_chi_one F E σ hσ n hn).2.2 g
private theorem e_proj [IsGalois F E] {σ : E ≃ₐ[F] E} (hσ : σ = 1 ∨ ∀ τ, τ ∈ Subgroup.zpowers σ) {n : ℕ}
    {μ : Measure (normOneGL E n)} [μ.IsHaarMeasure] {θ : Twist μ} (hθ : IsGalTwist σ θ)
    {g g' : AdelicGLn.AdelicGL E n} (hg : mapGL n (galAd σ) g = g') {x y : normOneGL E n}
    (hx : (x : AdelicGLn.AdelicGL E n) = g * (centralSection E n (detModule E n g))⁻¹)
    (hy : (y : AdelicGLn.AdelicGL E n) = g' * (centralSection E n (detModule E n g'))⁻¹) :
    θ.e x = y := by
  apply Subtype.ext
  rw [hθ, hx, hy, map_mul, map_inv, gal_central, hg, ← hg, gal_module σ hσ]
private theorem e_finProj [IsGalois F E] {σ : E ≃ₐ[F] E} (hσ : σ = 1 ∨ ∀ τ, τ ∈ Subgroup.zpowers σ) {n : ℕ}
    {μ : Measure (normOneGL E n)} [μ.IsHaarMeasure] {θ : Twist μ} (hθ : IsGalTwist σ θ)
    {u u' : AdelicGLn.FiniteAdelicGL E n} (h : mapGL n (galAd σ) (finEmb E n u) = finEmb E n u') :
    θ.e (MultiplicityOne.finProj E n u) = MultiplicityOne.finProj E n u' :=
  e_proj hσ hθ h rfl rfl
private theorem ad_ext {n : ℕ} {g h : AdelicGLn.AdelicGL E n}
    (hi : UpperTheory.ConvolutionTheory.T4.pI E n g = UpperTheory.ConvolutionTheory.T4.pI E n h)
    (hf : ∀ v : Pl F, UpperTheory.ConvolutionTheory.T4.pE E n v g = UpperTheory.ConvolutionTheory.T4.pE E n v h) : g = h := by
  refine Units.ext (Matrix.ext fun a b => Prod.ext ?_ ?_)
  · exact congrFun (congrFun (congrArg (fun x : GL (Fin n) (InfiniteAdeleRing E) => x.val) hi) a) b
  · refine FiniteAdeleRing.ext E fun w => ?_
    have h1 := congrFun (congrFun (congrArg (fun x : GL (Fin n) (CompletionsOver E (w.under (𝓞 F))) => x.val)
      (hf (w.under (𝓞 F)))) a) b
    exact congrFun h1 ⟨w, inferInstance⟩
private theorem pI_finEmb {n : ℕ} (u : AdelicGLn.FiniteAdelicGL E n) : UpperTheory.ConvolutionTheory.T4.pI E n (finEmb E n u) = 1 :=
  congrArg Prod.fst (prodEquiv_finEmb u)
private theorem cmp_pE {n : ℕ} (p : Pl F) (u : PlacesOver E p) (g : AdelicGLn.AdelicGL E n) :
    GM.cmp u (UpperTheory.ConvolutionTheory.T4.pE E n p g) = finAt u.1 g :=
  Units.ext (Matrix.ext fun _ _ => rfl)
private theorem gl_ext {n : ℕ} {p : Pl F} {x y : GL (Fin n) (CompletionsOver E p)} (h : ∀ u, GM.cmp u x = GM.cmp u y) : x = y :=
  Units.ext (Matrix.ext fun a b => funext fun u =>
    congrFun (congrFun (congrArg (fun z : GL (Fin n) (u.1.adicCompletion E) => z.val) (h u)) a) b)
private theorem over_unique {v p : Pl F} (u : PlacesOver E v) (u' : PlacesOver E p) (h : u.1 = u'.1) : v = p := by
  have h1 : v.asIdeal = u.1.asIdeal.under (𝓞 F) := u.2.over
  have h2 : p.asIdeal = u'.1.asIdeal.under (𝓞 F) := u'.2.over
  exact HeightOneSpectrum.ext (by rw [h1, h2, h])
private theorem fin_local {n : ℕ} (w : Pl E) (x : GL (Fin n) (w.adicCompletion E)) :
    finAt w (finEmb E n (AdelicGLn.localEmbedding w x)) = x :=
  (UpperTheory.ConvolutionTheory.Tf.locEmb E n w).2.1 x
private theorem fin_local_ne {n : ℕ} {w u : Pl E} (h : u ≠ w) (x : GL (Fin n) (w.adicCompletion E)) :
    finAt u (finEmb E n (AdelicGLn.localEmbedding w x)) = 1 :=
  (UpperTheory.ConvolutionTheory.Tf.locEmb E n w).2.2.1 u h x
private theorem pE_local_ne {n : ℕ} {v p : Pl F} (hv : v ≠ p) (w : PlacesOver E p) (x : GL (Fin n) (w.1.adicCompletion E)) :
    UpperTheory.ConvolutionTheory.T4.pE E n v (finEmb E n (AdelicGLn.localEmbedding w.1 x)) = 1 := by
  refine gl_ext fun u => ?_
  rw [cmp_pE, map_one, fin_local_ne (fun e => hv (over_unique u w e))]
private theorem gal_local {σ : E ≃ₐ[F] E} {n : ℕ} {v : Pl F} {w : PlacesOver E v} (hw : ∀ u : PlacesOver E v, u = w)
    {s : Gw n w.1 →* Gw n w.1} (hs : IsLocGal σ w s) (y : Gw n w.1) :
    mapGL n (galAd σ) (finEmb E n (AdelicGLn.localEmbedding w.1 y)) =
      finEmb E n (AdelicGLn.localEmbedding w.1 (s y)) := by
  have hc := UpperTheory.adele_galois_action_baseChange_compat F E σ n
  refine ad_ext (F := F) ?_ fun v' => ?_
  · rw [hc.1, pI_finEmb, pI_finEmb, map_one]
  · rw [hc.2.1 v']
    by_cases hv : v' = v
    · subst hv
      refine gl_ext fun u => ?_
      obtain rfl := hw u
      rw [hs, cmp_pE, cmp_pE, fin_local, fin_local]
    · rw [pE_local_ne hv, pE_local_ne hv, map_one]
private theorem eW_apply {v : Pl F} (w : PlacesOver E v) (hw : ∀ u : PlacesOver E v, u = w)
    (y : CompletionsOver E v) : eW w hw y = y w := rfl
private theorem sOf_isLocGal (σ : E ≃ₐ[F] E) {v : Pl F} (w : PlacesOver E v) (hw : ∀ u : PlacesOver E v, u = w) (n : ℕ) :
    IsLocGal σ w ((sOf σ w hw n : Gw n w.1 ≃ₜ* Gw n w.1) : Gw n w.1 →* Gw n w.1) := by
  intro g
  refine Units.ext (Matrix.ext fun a b => ?_)
  change (galFin σ v ((g : Matrix (Fin n) (Fin n) (CompletionsOver E v)) a b)) w =
    rr σ w hw (((g : Matrix (Fin n) (Fin n) (CompletionsOver E v)) a b) w)
  rw [rr_apply, eW_apply]
  have : (eW w hw).symm (((g : Matrix (Fin n) (Fin n) (CompletionsOver E v)) a b) w) =
      (g : Matrix (Fin n) (Fin n) (CompletionsOver E v)) a b := by
    rw [RingEquiv.symm_apply_eq]; rfl
  rw [this]
end SlopeTestRemainingChoices
end
end

set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Filter GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.CuspidalSpectrum GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets GlobalTheory.PRep Formalism.BasicNotions GlobalTheory.CuspRep GlobalTheory.SmGL PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Geo GroundTheory.Global GroundTheory.Global.SemiLocal UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.L1 UpperTheory.ConvolutionTheory.C
open scoped TensorProduct
open GroundTheory.Global.AdeleBaseChange
noncomputable section
namespace UpperTheory.ConvolutionTheory.C
theorem _root_.solution :
    UpperTheory.ConvolutionTheory.C.LocGalEx := by
  intro F E _ _ _ _ _ _ σ hp n v w hns
  have hw : ∀ u : PlacesOver E v, u = w := fun u => PositivityTheory.tft.PlacesPf.unique_of_not_split hp v hns w u
  have hσ : σ = 1 ∨ ∀ τ, τ ∈ Subgroup.zpowers σ := by
    by_cases h1 : σ = 1
    · exact Or.inl h1
    · right
      intro τ
      haveI : Fact (Module.finrank F E).Prime := ⟨hp⟩
      exact mem_zpowers_of_prime_card (IsGalois.card_aut_eq_finrank F E) h1
  have hloc := sOf_isLocGal σ w hw n
  refine ⟨hw, sOf σ w hw n, hloc, fun μ _ θ hθ => ?_⟩
  have hint : ∀ g x, θ.U (rhoL μ w.1 g x) = rhoL μ w.1 (sOf σ w hw n g) (θ.U x) := fun g x => by
    change θ.U (rightRegularRep (rationalGLOne E n) μ (MultiplicityOne.finProj E n _) x) =
      rightRegularRep (rationalGLOne E n) μ (MultiplicityOne.finProj E n _) (θ.U x)
    rw [(UpperTheory.ConvolutionTheory.Dp.twUnitary E n μ θ).2.2, e_finProj hσ hθ (gal_local hw hloc g)]
    rfl
  refine ⟨hint, fun V τ hV hVU hocc => ?_⟩
  obtain ⟨U, hU, -, -⟩ := UpperTheory.ConvolutionTheory.C.twistUnitary E n μ θ
  have hUa : ∀ x, θ.U x = U x := fun x => by rw [← hU]; rfl
  set s := sOf σ w hw n with hs
  let τ' : SmIrr (Gw n w.1) := twRep τ s.symm
  have hocc' : Occurs μ V w.1 τ' := by
    obtain ⟨f, hf0, hfV, hf⟩ := hocc
    refine ⟨(θ.U : LL μ →ₗ[ℂ] LL μ) ∘ₗ f, ?_, fun x => ?_, fun g (x : τ.V) => ?_⟩
    · intro h0
      refine hf0 (LinearMap.ext fun x => U.injective ?_)
      have h : θ.U (f x) = 0 := LinearMap.congr_fun h0 x
      rw [hUa] at h
      rw [h, LinearMap.zero_apply, map_zero]
    · rw [← hVU]
      exact ⟨f x, hfV x, rfl⟩
    · have e := hint (s.symm g) (f x)
      rw [s.apply_symm_apply, ← hf] at e
      exact e
  letI : MeasurableSpace (Gw n w.1) := borel _
  haveI : BorelSpace (Gw n w.1) := ⟨rfl⟩
  obtain ⟨-, h2, -⟩ := UpperTheory.ConvolutionTheory.C.occursBasics E n μ V w.1 Measure.haar hV
  obtain ⟨J⟩ := h2 τ' τ hocc' hocc
  refine ⟨J.toLinearEquiv, fun g x => ?_⟩
  have e := Representation.IntertwiningMap.isIntertwining _ _ J.toIntertwiningMap (s g) x
  have e2 : τ'.ρ (s g) = τ.ρ g := congrArg τ.ρ (s.symm_apply_apply g)
  rw [e2] at e
  exact e
end UpperTheory.ConvolutionTheory.C
