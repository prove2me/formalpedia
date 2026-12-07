-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.KLI.locHyp_of_k
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T03:41:29.948259+00:00
-- url     : https://prove2.me/submissions/aef162da-31f4-4e61-8a61-66bfe6e86b68

import Definitions.hex_6c.hex_38.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalOperatorBlocks_GoodSigPq
import Definitions.hex_98.hex_4e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_SplitStab
import Definitions.hex_28.hex_ef.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_IsLatRepL
import Definitions.hex_d2.hex_79.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilDatumProperties
import Definitions.hex_50.hex_f8.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilKlocopAway
import Definitions.hex_54.hex_9a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilKfockGood
import Definitions.hex_a4.hex_58.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilKlocopLocForm
import Definitions.hex_a1.hex_63.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilKlocopMChar
import Definitions.hex_64.hex_db.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilKlocopCore
import Definitions.hex_9a.hex_34.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilKlocopLocNbar
import Definitions.hex_68.hex_3b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilKlocopLocJJ
import Definitions.hex_1f.hex_78.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilKlocinstCont
import Definitions.hex_1f.hex_71.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelWeilKlocinstInst
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_94.hex_8f.Thm_Formalism_IndefR_FWT_IsModelBaseFrameFamily_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_08.hex_e3.Thm_Formalism_PairingDivisionLocalBalance_GeV_mul
import Theorems.hex_d8.hex_95.Thm_Formalism_PairingDivisionLocalBalance_GeV_one
import Theorems.hex_c2.hex_62.Thm_GlobalTheory_AdelicSvN_Realised_mul
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_db.hex_0e.Thm_GlobalTheory_Chamber_IsGMFam_mul
import Theorems.hex_1e.hex_cc.Thm_GlobalTheory_ClassParam_Intw_mul
import Theorems.hex_5b.hex_f1.Thm_GlobalTheory_ClassParam_Iso_mul
import Theorems.hex_6c.hex_1d.Thm_GlobalTheory_DoubleCosetComm_InDC_mul
import Theorems.hex_b0.hex_c5.Thm_GlobalTheory_FinWeilO_IsLatRep_cont
import Theorems.hex_20.hex_fe.Thm_GlobalTheory_GaugeEx_HermMod_Scales_mul
import Theorems.hex_9b.hex_6f.Thm_GlobalTheory_Grow_ModGrowthExp_mul
import Theorems.hex_f4.hex_c0.Thm_GlobalTheory_Grow_ModGrowth_mul
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_4b.hex_08.Thm_GlobalTheory_HeckeGal_IsLAdicOf_mul
import Theorems.hex_14.hex_7a.Thm_GlobalTheory_InertParity_Ev_mul
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_InertParity_Ev_one
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_InertTrivial_Gen_mul
import Theorems.hex_b5.hex_55.Thm_GlobalTheory_LFun_UnrAt_mul
import Theorems.hex_f0.hex_f2.Thm_GlobalTheory_LocDict_Lifts_mul
import Theorems.hex_ba.hex_de.Thm_GlobalTheory_LocGL_IsTameLift_mul
import Theorems.hex_52.hex_44.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_mul
import Theorems.hex_61.hex_23.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_mul
import Theorems.hex_f8.hex_ed.Thm_GlobalTheory_Mem_Chr_HChar_ResEta_mul
import Theorems.hex_89.hex_51.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_mul
import Theorems.hex_ee.hex_fe.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_mul
import Theorems.hex_cc.hex_b4.Thm_GlobalTheory_Mem_PosDirichlet_mul
import Theorems.hex_5e.hex_23.Thm_GlobalTheory_MulPull_HasGen_mul
import Theorems.hex_65.hex_eb.Thm_GlobalTheory_MulSplit_IsG_mul
import Theorems.hex_94.hex_d2.Thm_GlobalTheory_NbVec_IntE_mul
import Theorems.hex_02.hex_54.Thm_GlobalTheory_NormSign_EvenSq_mul
import Theorems.hex_13.hex_3c.Thm_GlobalTheory_OddRank_Ex_mul
import Theorems.hex_90.hex_c2.Thm_GlobalTheory_PairingLevels_Rep_mul
import Theorems.hex_be.hex_29.Thm_GlobalTheory_PairingLevels_Rep_one
import Theorems.hex_85.hex_dd.Thm_GlobalTheory_Phase_IsMu_mul
import Theorems.hex_7e.hex_b4.Thm_GlobalTheory_Phase_Ph_mul
import Theorems.hex_e6.hex_57.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_mul
import Theorems.hex_cd.hex_c4.Thm_GlobalTheory_RatAut_IsRat_mul
import Theorems.hex_c8.hex_8c.Thm_GlobalTheory_RatAut_IsScalar_mul
import Theorems.hex_5d.hex_af.Thm_GlobalTheory_RootEx_Radical_Uni_mul
import Theorems.hex_ac.hex_f1.Thm_GlobalTheory_RootEx_Supp_Bd_mul
import Theorems.hex_1b.hex_ef.Thm_GlobalTheory_SecRingIso_FnCorresp_mul
import Theorems.hex_05.hex_56.Thm_GlobalTheory_SecRingIso_FnCorresp_one
import Theorems.hex_28.hex_9f.Thm_GlobalTheory_SecRingIso_IsQuot_mul
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_24.hex_f8.Thm_GlobalTheory_SplitFlip_CondLE_mul
import Theorems.hex_55.hex_56.Thm_GlobalTheory_SplitHecke_GInt_mul
import Theorems.hex_ac.hex_8d.Thm_GlobalTheory_SplitHecke_IntM_mul
import Theorems.hex_90.hex_6e.Thm_GlobalTheory_SqZero_IsLiftAlong_mul
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul
import Theorems.hex_39.hex_45.Thm_GlobalTheory_StepLaw_ResAt_mul
import Theorems.hex_50.hex_7d.Thm_GlobalTheory_StepLaw_UnrOff_mul
import Theorems.hex_95.hex_49.Thm_GlobalTheory_ThK_locOp_lin
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_0f.hex_e4.Thm_GlobalTheory_VacuumScalar_UnitAt_mul
import Theorems.hex_eb.hex_6a.Thm_GlobalTheory_WeilMul_CommV_mul
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_e3.hex_31.Thm_PositivityTheory_SiegelWeilFormula_KFock_goodAwayEx_k
import Theorems.hex_ba.hex_87.Thm_PositivityTheory_SiegelWeilFormula_KLI_locOp_cont_k
import Theorems.hex_1f.hex_35.Thm_PositivityTheory_SiegelWeilFormula_RD_k_locOp_lin
import Theorems.hex_be.hex_5e.Thm_PositivityTheory_SiegelWeilFormula_RD_k_locOp_mM_law
import Theorems.hex_69.hex_32.Thm_PositivityTheory_SiegelWeilFormula_RD_k_locOp_mul
import Theorems.hex_cd.hex_68.Thm_PositivityTheory_SiegelWeilFormula_RD_k_locOp_nU
import Theorems.hex_0c.hex_b5.Thm_PositivityTheory_SiegelWeilFormula_RD_k_locOp_nbar
import Theorems.hex_05.hex_01.Thm_PositivityTheory_SiegelWeilFormula_RD_k_locOp_one
import Theorems.hex_65.hex_b6.Thm_PositivityTheory_SiegelWeilFormula_RD_k_localOperator_longWeyl_integral
import Theorems.hex_99.hex_de.Thm_PositivityTheory_SiegelWeilFormula_RD_locOp_lin
import Theorems.hex_ca.hex_b1.Thm_PositivityTheory_SiegelWeilFormula_RD_locOp_mM_law
import Theorems.hex_ba.hex_f8.Thm_PositivityTheory_SiegelWeilFormula_RD_locOp_mul
import Theorems.hex_84.hex_b0.Thm_PositivityTheory_SiegelWeilFormula_RD_locOp_nU
import Theorems.hex_aa.hex_d1.Thm_PositivityTheory_SiegelWeilFormula_RD_locOp_nbar
import Theorems.hex_33.hex_0b.Thm_PositivityTheory_SiegelWeilFormula_RD_locOp_one
import Theorems.hex_57.hex_7c.Thm_PositivityTheory_SiegelWeilFormula_RD_localOperator_longWeyl_integral
import Theorems.hex_be.hex_8c.Thm_PositivityTheory_ThKW_IsRatF_mul
import Theorems.hex_4c.hex_d6.Thm_PositivityTheory_ThKW_IsScalarF_mul
import Theorems.hex_b9.hex_40.Thm_PositivityTheory_ThKW_LatA_cont
import Theorems.hex_cb.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_mul
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open scoped TensorProduct NNReal Matrix SchwartzMap Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw PositivityTheory.SiegelWeilFormula
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KLI
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace PositivityTheory.SiegelWeilFormula.KLI
theorem _root_.solution (hT : _root_.PositivityTheory.SiegelWeilFormula.TAll_k) (hA : _root_.PositivityTheory.SiegelWeilFormula.SiegelWeilDatumProperties) {d : _root_.PositivityTheory.SiegelWeilFormula.SD_k σ} (R : _root_.PositivityTheory.SiegelWeilFormula.RD_k d) {w : InfinitePlace F}
    {L : GR d.n → ((Fin d.m → Fin d.n → ℂ) → ℂ) → (Fin d.m → Fin d.n → ℂ) → ℂ} (hL : R.IsLocOp w L) :
    LocHyp (R.sg w) L := by
  have hG : _root_.PositivityTheory.SiegelWeilFormula.GoodAwayEx_k := _root_.PositivityTheory.SiegelWeilFormula.KFock.goodAwayEx_k
  refine
    { sw := fun y f hf => (hL y f hf).1
      one := R.locOp_one hT hG hL
      mul := R.locOp_mul hT hG hL
      lin := R.locOp_lin hT hG hL
      nU := R.locOp_nU hT hG hL
      mM := ?_
      nbar := ?_
      longWeylFunctional := R.localOperator_longWeyl_integral hT hA hG hL
      cont := _root_.PositivityTheory.SiegelWeilFormula.KLI.locOp_cont_k hT R hL }
  · obtain ⟨k, hk⟩ := R.locOp_mM_law w hT hG hL
    exact ⟨k, fun y a ha hy f hf => hk y a ha hy f hf⟩
  · obtain ⟨C, s, κ, ε, hs, hκ, h4, hf, -, hs2, hη⟩ := R.locOp_nbar hT hA hG hL
    exact ⟨C, s, κ, ((ε : ℤ) : ℂ) * R.ζ⁻¹ * R.ζ⁻¹, hs, hκ, hs2, hη, h4, fun y c hc hy f hf' => hf y c hc hy f hf'⟩
end PositivityTheory.SiegelWeilFormula.KLI
