-- Prove2me | Definitions.hex_22.hex_93.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_PfHRel
-- name    : PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_PfHRel
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T14:49:31.658304+00:00
-- url     : https://prove2.me/theorems/2293fbdb-06fd-53a6-a143-d7d6fbe48dd6
-- title:
--   Pf HRel
-- statement:
--   Definitions and structural lemmas for Pf HRel, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/PfHRel.lean

import Definitions.hex_06.hex_c6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_IsHolVOf
import Theorems.hex_47.hex_29.Thm_Formalism_FourierDecayAlt_P_B2x3_Grp_val_inv
import Theorems.hex_93.hex_f7.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_inv
import Theorems.hex_1b.hex_e1.Thm_Formalism_FourierDecayAlt_P_Fr8_asm
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_51.hex_43.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_inv_val
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_ec.hex_47.Thm_Formalism_FourierDecayAlt_P_Qx4_Dec_inv
import Theorems.hex_87.hex_a3.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_inv
import Theorems.hex_43.hex_5a.Thm_Formalism_FourierDecayAlt_P_WirtingerIntegrationByParts_Bd_inv
import Theorems.hex_25.hex_f1.Thm_Formalism_HermitianLattices_Ext_L3_BallB_IsStep_change
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_7b.hex_fe.Thm_Formalism_L2_NC_HC_At_inv
import Theorems.hex_58.hex_f7.Thm_Formalism_L2_SG_NormCut_PsiNatEquivPf_IsUTm_inv_val
import Theorems.hex_1f.hex_c0.Thm_Formalism_L2_SG_Pf_NormUnitsOrthogonality_NU_inv
import Theorems.hex_74.hex_6a.Thm_Formalism_L2_SG_RealObj_InfCut_ProductExactness_inv_val
import Theorems.hex_41.hex_66.Thm_Formalism_MainNotions_BridgeLemma_LocGen_inv
import Theorems.hex_ea.hex_3c.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Rep_inv
import Theorems.hex_aa.hex_b7.Thm_Formalism_MainNotions_GL3Columns_IsRatU_inv
import Theorems.hex_94.hex_24.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_ext
import Theorems.hex_76.hex_3a.Thm_Formalism_MainNotions_Pf14_asm
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_e3.hex_24.Thm_GlobalTheory_CMVal_Euler_LocIn_inv
import Theorems.hex_ff.hex_33.Thm_GlobalTheory_CharVal_MaxV_inv
import Theorems.hex_6d.hex_05.Thm_GlobalTheory_DivDual_Dv_inv
import Theorems.hex_1c.hex_16.Thm_GlobalTheory_DoubleCosetComm_InDC_inv
import Theorems.hex_a2.hex_a7.Thm_GlobalTheory_EllipticCM_IsAnalyticIso_ext
import Theorems.hex_aa.hex_1f.Thm_GlobalTheory_FlagBundle_Mat_inv_mul
import Theorems.hex_83.hex_0d.Thm_GlobalTheory_FlagBundle_Mat_mul_inv
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_c6.hex_b2.Thm_GlobalTheory_GalChar_AlmostIn_inv
import Theorems.hex_17.hex_9b.Thm_GlobalTheory_GeneratorLaw_Rep_inv
import Theorems.hex_57.hex_ab.Thm_GlobalTheory_GroupGlue_MulCompat_inv
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_HeckeGal_IsLAdicOf_inv
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_ab.hex_97.Thm_GlobalTheory_InertTrivial_Gen_inv_mul
import Theorems.hex_64.hex_59.Thm_GlobalTheory_KS_InvHom_inv_mul
import Theorems.hex_2a.hex_e6.Thm_GlobalTheory_LFun_UnrAt_inv
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_LFun_val_inv
import Theorems.hex_73.hex_d8.Thm_GlobalTheory_LamTie_TeichTriv_inv
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_ee.hex_9a.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_inv
import Theorems.hex_44.hex_2b.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_inv
import Theorems.hex_c5.hex_c0.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_inv
import Theorems.hex_fa.hex_0b.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_inv
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_ac.hex_5b.Thm_GlobalTheory_RelExp_HolAt_inv
import Theorems.hex_35.hex_07.Thm_GlobalTheory_SS_ArcInf_Red_inv
import Theorems.hex_b0.hex_1c.Thm_GlobalTheory_SimilUnit_IsVal_inv
import Theorems.hex_b2.hex_34.Thm_GlobalTheory_SmGL_IsSmoothChar_inv
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_94.hex_df.Thm_GlobalTheory_Specialise_Specializes_inv
import Theorems.hex_2e.hex_43.Thm_GlobalTheory_SplitHecke_GInt_inv
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_6f.hex_09.Thm_GlobalTheory_StepLaw_ResAt_inv
import Theorems.hex_c8.hex_62.Thm_GlobalTheory_StepLaw_UnrOff_inv
import Theorems.hex_c7.hex_97.Thm_GlobalTheory_SymFrame_HasGen_inv
import Theorems.hex_ec.hex_e8.Thm_GlobalTheory_ThetaCompare_Reg_inv
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_8b.hex_48.Thm_GlobalTheory_TwistZero_Triv_inv
import Theorems.hex_9e.hex_35.Thm_GlobalTheory_UT_PhiOrder_Rep_inv
import Theorems.hex_7d.hex_b1.Thm_GlobalTheory_UT_SymFrame_GRep_inv
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_d5.hex_a1.Thm_GlobalTheory_VecInv_Stab_inv
import Theorems.hex_4f.hex_10.Thm_GlobalTheory_VecInv_UnrOff_inv
import Theorems.hex_22.hex_34.Thm_GlobalTheory_WeightPoint_HasWtGen_inv
import Theorems.hex_67.hex_ec.Thm_GlobalTheory_ZH_MinorBundle_val_inv
import Theorems.hex_58.hex_66.Thm_GlobalTheory_ZH_PowSec_Reg_inv
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_e1.hex_6b.Thm_GlobalTheory_ZH_TorusVal_NormIs_inv
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_1a.hex_90.Thm_P2M_Formalism_BasicNotions_Examples__NZ_IsZPow_inv_e1899a1474fc
import Theorems.hex_05.hex_48.Thm_PI_GGConvScalarW_IsUTm_inv_val
import Theorems.hex_88.hex_4b.Thm_PI_LocMassTypW_SD_ext
import Theorems.hex_fa.hex_20.Thm_PI_PolynomialProperness_GN_inv_mul
import Theorems.hex_3f.hex_90.Thm_PI_PolynomialProperness_GN_mul_inv
import Theorems.hex_94.hex_d6.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_SD_ext
import Theorems.hex_75.hex_79.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_LUPf_LowU_inv
import Theorems.hex_1e.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_inv
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_cc.hex_77.Thm_WlocSk_Grp_inv_mul
import Theorems.hex_1a.hex_c9.Thm_WlocSk_Grp_mul_inv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_inv


set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.HeckeGal GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Base UpperTheory.V.Sd UpperTheory.V.Sd.Wc
namespace UpperTheory.Esk.HeckeRelationLemmas
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
def asm (g : InfinitePlace F → GL (Fin 2) ℝ) : GL (Fin 2) (TR.Rinf F) where
  val := Matrix.of fun i j v => (g v).val i j
  inv := Matrix.of fun i j v => (g v)⁻¹.val i j
  val_inv := by
    refine Matrix.ext fun i j => funext fun v => ?_
    have h := congrFun (congrFun (g v).mul_inv i) j
    rw [Matrix.mul_apply, Fin.sum_univ_two] at h
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    change (g v).val i 0 * (g v)⁻¹.val 0 j + (g v).val i 1 * (g v)⁻¹.val 1 j = (1 : Matrix (Fin 2) (Fin 2) (TR.Rinf F)) i j v
    rw [h]
    fin_cases i <;> fin_cases j <;> rfl
  inv_val := by
    refine Matrix.ext fun i j => funext fun v => ?_
    have h := congrFun (congrFun (g v).inv_mul i) j
    rw [Matrix.mul_apply, Fin.sum_univ_two] at h
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    change (g v)⁻¹.val i 0 * (g v).val 0 j + (g v)⁻¹.val i 1 * (g v).val 1 j = (1 : Matrix (Fin 2) (Fin 2) (TR.Rinf F)) i j v
    rw [h]
    fin_cases i <;> fin_cases j <;> rfl
end UpperTheory.Esk.HeckeRelationLemmas


