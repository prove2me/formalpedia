-- Prove2me | solution 1 for GlobalTheory.BottomFieldDict.apply_minorPol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T04:16:30.459179+00:00
-- url     : https://prove2.me/submissions/812aa407-32e7-4b86-a589-527b395a5bdd

import Mathlib
import Definitions.hex_21.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_TwistPlacesOffPrimeQZero
import Definitions.hex_4f.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BottomExistsIntegrable
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_f1.hex_51.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DictAt
import Definitions.hex_69.hex_84.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_ThetaIntegralsAgree
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_ea.hex_c6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ToricSymbols
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_fd.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsVacuumMovedThetaVacuum
import Definitions.hex_9d.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelJetsOfTranslateJets
import Definitions.hex_4b.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemGfCOfSuppAt
import Definitions.hex_70.hex_05.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteHeisenbergTranslateSelfDualVacuumFockJets
import Definitions.hex_59.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockVacEqJets
import Definitions.hex_ae.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockJetVacuumEqConstMulPeriodScaledJet
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_fb.hex_95.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PeriodAlgebraicIdealExpansion
import Theorems.hex_7a.hex_52.Thm_GlobalTheory_BottomFieldDict_card_of_mem_support
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_36.hex_08.Thm_Formalism_FG_InvIntVAux_Low_sum
import Theorems.hex_69.hex_40.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_sum
import Theorems.hex_89.hex_15.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_sum
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_d0.hex_bc.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_sum
import Theorems.hex_86.hex_aa.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_Good_sum
import Theorems.hex_3b.hex_68.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_sum
import Theorems.hex_18.hex_4b.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Cl_sum
import Theorems.hex_5d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_sum
import Theorems.hex_ba.hex_74.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_sum
import Theorems.hex_b6.hex_44.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_sum
import Theorems.hex_62.hex_16.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_sum
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_db.hex_b7.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_sum
import Theorems.hex_9b.hex_73.Thm_Formalism_FourierDecayAlt_P_Qx6_IntJ_sum
import Theorems.hex_e8.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_sum
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul
import Theorems.hex_11.hex_7e.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_sum
import Theorems.hex_ac.hex_cd.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_sum
import Theorems.hex_7b.hex_0a.Thm_Formalism_FourierDecayAlt_P_WirtingerIntegrationByParts_Bd_sum
import Theorems.hex_84.hex_56.Thm_Formalism_GM_GammaExpansion_IsPD_sum
import Theorems.hex_76.hex_c0.Thm_Formalism_GM_M_SSD_SFree_sum
import Theorems.hex_4e.hex_6a.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_sum
import Theorems.hex_42.hex_7b.Thm_Formalism_GM_gammaIntegralityLemmas_IVP_sum
import Theorems.hex_9c.hex_6c.Thm_Formalism_GM_gammaIntegralityLemmas_IsIntP_sum
import Theorems.hex_d2.hex_56.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_A1_LeadAt_sum
import Theorems.hex_e3.hex_fc.Thm_Formalism_L2_Col_FunAt_sum
import Theorems.hex_50.hex_94.Thm_Formalism_L2_Col_LinOn_sum
import Theorems.hex_1b.hex_44.Thm_Formalism_L2_Ker_IntOff_sum
import Theorems.hex_cc.hex_4b.Thm_Formalism_L2_Th1_F_EndoZ_T_sum
import Theorems.hex_87.hex_9d.Thm_Formalism_L2_Th1_F_Universal_IsU_sum
import Theorems.hex_f5.hex_2e.Thm_Formalism_LT_CoeffP_Bd_sum
import Theorems.hex_ca.hex_3c.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_HomG_sum
import Theorems.hex_cd.hex_3c.Thm_Formalism_MainNotions_ColumnSystems_Pf_IsMult_sum
import Theorems.hex_5e.hex_f9.Thm_Formalism_MainNotions_G_ColumnFamilies_Oval_sum
import Theorems.hex_54.hex_a4.Thm_Formalism_MainNotions_G_Joints_HomD_sum
import Theorems.hex_ee.hex_84.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_SuppIn_sum
import Theorems.hex_06.hex_47.Thm_Formalism_MainNotions_LatticeVariant_IntIn_sum
import Theorems.hex_d1.hex_5a.Thm_Formalism_MainNotions_LemmaBAlt_B2_Ord_sum
import Theorems.hex_62.hex_3d.Thm_Formalism_MainNotions_LemmaBAlt_HomD_sum
import Theorems.hex_ad.hex_bd.Thm_Formalism_MainNotions_PlaneGram_CostOK_sum
import Theorems.hex_c8.hex_a4.Thm_Formalism_MainNotions_PlaneGram_TwistData_Good_monomial
import Theorems.hex_93.hex_7e.Thm_Formalism_MainNotions_PlaneGram_TwistData_Good_sum
import Theorems.hex_ba.hex_47.Thm_Formalism_MainNotions_Proposition5Numerics_CoefGe_monomial
import Theorems.hex_44.hex_b7.Thm_Formalism_MainNotions_Proposition5Numerics_CoefGe_sum
import Theorems.hex_09.hex_dd.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_sum
import Theorems.hex_7b.hex_62.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_sum
import Theorems.hex_4e.hex_32.Thm_Formalism_MainNotions_flipOneThree_Pf_QB_CoefHom_sum
import Theorems.hex_fe.hex_4f.Thm_Formalism_PairingDivisionLocalBalance_GeV_sum
import Theorems.hex_bd.hex_06.Thm_GlobalTheory_AbLaw_SecBC_Rep_sum
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_c7.hex_b3.Thm_GlobalTheory_ArcPts_IsFactor_sum
import Theorems.hex_cd.hex_ed.Thm_GlobalTheory_ConstTan_IsJet_sum
import Theorems.hex_0e.hex_f5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PeriodMapPresentation_IsPeriodMap_map_smul
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_a4.hex_df.Thm_GlobalTheory_IsGradedMap_sum
import Theorems.hex_58.hex_0f.Thm_GlobalTheory_IsSymplecticFamily_sum
import Theorems.hex_d4.hex_0c.Thm_GlobalTheory_LastSteps_Good_sum
import Theorems.hex_d8.hex_1a.Thm_GlobalTheory_ModelSum_HasModel_sum
import Theorems.hex_bd.hex_a3.Thm_GlobalTheory_MultMem_LinOn_sum
import Theorems.hex_7c.hex_06.Thm_GlobalTheory_NormSum_KernelAt_Cmb_sum
import Theorems.hex_0d.hex_2b.Thm_GlobalTheory_ProdThetaConj_ConjPair_sum
import Theorems.hex_83.hex_4a.Thm_GlobalTheory_ProductJets_AlgLe_sum
import Theorems.hex_d8.hex_36.Thm_GlobalTheory_ProjVar_Var_HasVal_sum
import Theorems.hex_c1.hex_01.Thm_GlobalTheory_SW_KernSum_Tame_sum
import Theorems.hex_6a.hex_3b.Thm_GlobalTheory_ThetaAlgebraic_Gen_sum
import Theorems.hex_96.hex_df.Thm_GlobalTheory_ThetaAlgebraic_Good_sum
import Theorems.hex_48.hex_28.Thm_GlobalTheory_ThetaConj_CjF_sum
import Theorems.hex_c1.hex_5c.Thm_GlobalTheory_ThetaModelGroup_RegAt_sum
import Theorems.hex_94.hex_49.Thm_GlobalTheory_ZH_FrameNorm_Reg_sum
import Theorems.hex_46.hex_40.Thm_GlobalTheory_ZH_PowSec_Reg_sum
import Theorems.hex_21.hex_bd.Thm_GlobalTheory_ZH_SecValue_ValM_sum
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_a7.hex_c0.Thm_P2M_GlobalTheory_FockPos_applyAt0_monomial__a7c255a9536b
import Theorems.hex_73.hex_b2.Thm_P2M_GlobalTheory_SW_RecSum_what__64d88fdf33d4
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_0a.hex_f5.Thm_PI_TermsAtPtFiniteW_IntE_sum
import Theorems.hex_91.hex_05.Thm_PI_UnitaryGroupMassFormula_PolyCoef_IsPD_sum
import Theorems.hex_a6.hex_6c.Thm_PI_WADVR_Sm_sum
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_a0.hex_94.Thm_ReciprocityTheory_PGsh_Up_MulStable_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim
open Formalism.L2.Host (HChar)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RowEx MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.BottomFieldDict
namespace GlobalTheory.BottomFieldDict
theorem _root_.solution {D : D7} {a d : ℕ} {n : D.what₂.Tau → ℕ} (U : GlobalTheory.NormSum.Tup D a d n)
    (l : MvPolynomial (GL3Theta.Idx D a d) ℂ →ₗ[ℂ] ℂ) (c p ζ : ℂ) (G : TaylorLogMetric.VC D a d → ℂ)
    (h : ∀ k : GL3Theta.Idx D a d →₀ ℕ, l (MvPolynomial.monomial k 1) =
      c * (p ^ (k.sum fun _ e => e) * (ζ * GL3Theta.applyAt0 D (MvPolynomial.monomial k 1) G))) :
    l (GlobalTheory.NormSum.minorPol D U) = c * p ^ (a * ∑ τ, n τ) * (ζ * GL3Theta.applyAt0 D (GlobalTheory.NormSum.minorPol D U) G) := by
  conv_lhs => rw [(GlobalTheory.NormSum.minorPol D U).as_sum]
  rw [map_sum l, GL3Theta.applyAt0, Finset.mul_sum _ _ ζ, Finset.mul_sum _ _ (c * p ^ (a * ∑ τ, n τ))]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hk := card_of_mem_support U hα
  rw [Finsupp.card_toMultiset] at hk
  have e : (MvPolynomial.monomial α ((GlobalTheory.NormSum.minorPol D U).coeff α) : MvPolynomial (GL3Theta.Idx D a d) ℂ) =
      (GlobalTheory.NormSum.minorPol D U).coeff α • MvPolynomial.monomial α 1 := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  have hk' : (α.sum fun _ e => e) = a * ∑ τ, n τ := hk
  rw [e, map_smul, h, GlobalTheory.FockPos.applyAt0_monomial', hk', smul_eq_mul]
  ring
end GlobalTheory.BottomFieldDict
