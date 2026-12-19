-- Prove2me | Definitions.hex_4c.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HoloOcc
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_HoloOcc
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T15:18:36.130849+00:00
-- url     : https://prove2.me/theorems/4c5934f3-1938-54a4-a7a5-098d00e2923b
-- title:
--   Holo Occ
-- statement:
--   Definitions and structural lemmas for Holo Occ, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/HoloOcc.lean

import Mathlib
import Definitions.hex_10.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TransferToDefiniteQuaternion
import Theorems.hex_ca.hex_49.Thm_Formalism_BaseCaseIdentities_OrdGE_neg
import Theorems.hex_d7.hex_3a.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_prod
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_08.hex_21.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_neg
import Theorems.hex_89.hex_4b.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_prod
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b8.hex_ce.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_neg
import Theorems.hex_26.hex_47.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPoly_neg
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_67.hex_15.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_Bdd_neg
import Theorems.hex_92.hex_f5.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_neg
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_25.hex_62.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_neg
import Theorems.hex_a9.hex_c2.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_neg
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_a2.hex_b2.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CW_neg
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_8f.hex_e0.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_neg
import Theorems.hex_62.hex_78.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_neg
import Theorems.hex_9a.hex_ff.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_prod
import Theorems.hex_6d.hex_66.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_neg
import Theorems.hex_74.hex_59.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_neg
import Theorems.hex_8e.hex_86.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_neg
import Theorems.hex_ad.hex_82.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_neg
import Theorems.hex_96.hex_25.Thm_Formalism_FourierDecayAlt_P_Qx6_IntJ_neg
import Theorems.hex_99.hex_7a.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_neg
import Theorems.hex_78.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_Rep_neg
import Theorems.hex_bc.hex_ca.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_neg
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_22.hex_2b.Thm_Formalism_GM_M_SSD_Good_prod
import Theorems.hex_99.hex_fb.Thm_Formalism_GM_M_SSD_SFree_prod
import Theorems.hex_b1.hex_49.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_neg
import Theorems.hex_b7.hex_4a.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_prod
import Theorems.hex_b2.hex_97.Thm_Formalism_GM_gammaIntegralityLemmas_IsIntP_neg
import Theorems.hex_b9.hex_7f.Thm_Formalism_GM_gammaIntegralityLemmas_IsIntP_prod
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_d7.hex_67.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_neg
import Theorems.hex_69.hex_e6.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_neg
import Theorems.hex_e7.hex_fb.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InI_neg
import Theorems.hex_20.hex_30.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_neg
import Theorems.hex_5d.hex_b5.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_A1_LeadAt_prod
import Theorems.hex_ba.hex_e7.Thm_Formalism_L2_Col_KernelArgumentHypothesisScalar_prod
import Theorems.hex_ba.hex_0e.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_neg
import Theorems.hex_c2.hex_ac.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_prod
import Theorems.hex_7b.hex_e8.Thm_Formalism_L2_Geo_Def_G1_IsFrame_map
import Theorems.hex_b8.hex_08.Thm_Formalism_L2_Ker_TorS_neg
import Theorems.hex_3e.hex_5c.Thm_Formalism_L2_SG_Pf_NormUnitsOrthogonality_NU_prod
import Theorems.hex_bd.hex_87.Thm_Formalism_L2_Th1_A_IsDer_neg
import Theorems.hex_d4.hex_5e.Thm_Formalism_L2_Th1_F_EndoZ_T_neg
import Theorems.hex_f5.hex_cf.Thm_Formalism_L2_Th1_F_EndoZ_T_prod
import Theorems.hex_d2.hex_d7.Thm_Formalism_MainNotions_BridgeCSB_Fil_neg
import Theorems.hex_43.hex_07.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_HomG_prod
import Theorems.hex_a7.hex_10.Thm_Formalism_MainNotions_ColumnSystems_Pf_HomW_prod
import Theorems.hex_28.hex_36.Thm_Formalism_MainNotions_ColumnSystems_Pf_IsMono_prod
import Theorems.hex_73.hex_41.Thm_Formalism_MainNotions_ColumnSystems_Pf_IsMult_neg
import Theorems.hex_78.hex_a5.Thm_Formalism_MainNotions_ColumnSystems_Pf_TCls_prod
import Theorems.hex_64.hex_c8.Thm_Formalism_MainNotions_ExistsIdealDenominator_PerI_prod
import Theorems.hex_3c.hex_75.Thm_Formalism_MainNotions_ExistsIdealDenominator_Per_prod
import Theorems.hex_85.hex_77.Thm_Formalism_MainNotions_G_Joints_HomD_neg
import Theorems.hex_7b.hex_29.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_prod
import Theorems.hex_0b.hex_ec.Thm_Formalism_MainNotions_LemmaBAlt_B2_Ord_neg
import Theorems.hex_e8.hex_aa.Thm_Formalism_MainNotions_LevelRaisingOperators_CommF_neg
import Theorems.hex_4d.hex_c9.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_neg
import Theorems.hex_20.hex_5b.Thm_Formalism_MainNotions_LevelRaisingOperators_LogD_prod
import Theorems.hex_4d.hex_4b.Thm_Formalism_MainNotions_LevelRaisingOperators_Rep_neg
import Theorems.hex_83.hex_d4.Thm_Formalism_MainNotions_PlaneGram_CostOK_prod
import Theorems.hex_30.hex_2c.Thm_Formalism_MainNotions_PlaneGram_Slope_prod
import Theorems.hex_a2.hex_0e.Thm_Formalism_MainNotions_Proposition5Numerics_CoefGe_prod
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_a9.hex_3b.Thm_Formalism_MainNotions_flipOneThree_Pf_QB_CoefHom_prod
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_dd.hex_0c.Thm_GlobalTheory_Cartier_CartierDiv_IsEqn_neg
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_4d.hex_cc.Thm_GlobalTheory_Fc_Row_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_ac.hex_ab.Thm_GlobalTheory_IsGradedMap_neg
import Theorems.hex_8b.hex_67.Thm_GlobalTheory_KeyRoot_IsValAt_map
import Theorems.hex_c2.hex_f3.Thm_GlobalTheory_KeyRoot_IsVal_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_80.hex_7f.Thm_GlobalTheory_NRows_Inputs_lam
import Theorems.hex_2b.hex_cc.Thm_GlobalTheory_ProjVar_Var_HasVal_neg
import Theorems.hex_93.hex_95.Thm_GlobalTheory_QBox_SV_prod
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_a0.hex_f6.Thm_GlobalTheory_StepData_IntM_neg
import Theorems.hex_98.hex_37.Thm_GlobalTheory_StepData_MaxM_neg
import Theorems.hex_25.hex_bb.Thm_GlobalTheory_TateTop_IsCoc_map
import Theorems.hex_42.hex_8c.Thm_GlobalTheory_ThetaAlgebraic_Gen_prod
import Theorems.hex_eb.hex_04.Thm_GlobalTheory_ThetaBundleSym_HasFactor_neg
import Theorems.hex_a0.hex_33.Thm_GlobalTheory_ThetaConj_ProdLin_Rel_prod
import Theorems.hex_da.hex_bf.Thm_GlobalTheory_ThetaModelGroup_IsLevel_neg
import Theorems.hex_ac.hex_b8.Thm_GlobalTheory_UT_PhiOrder_Rep_prod
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_5e.hex_ab.Thm_P2M_Formalism_BasicNotions_Examples__NZ_IsZPow_prod_eef26cbcc0b2
import Theorems.hex_b8.hex_59.Thm_P2M_Formalism_MainNotions_BridgeLemma__frSR_neg_09f9430af1eb
import Theorems.hex_d0.hex_e6.Thm_PI_TermsAtPtFiniteW_IntE_neg
import Theorems.hex_61.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_neg
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_a9.hex_54.Thm_ReciprocityTheory_PGsh_Up_MulStable_prod
import Theorems.hex_91.hex_4a.Thm_UpperTheory_MU_neg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N
open GlobalTheory.CuspRep UpperTheory.V.Af UpperTheory.V
namespace GlobalTheory.TfJl
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
def kw (lam : InfinitePlace F → DomWeight 2) (v : InfinitePlace F) : ℤ := (lam v).w 0 - (lam v).w 1 + 2
def IsHolo (lam : InfinitePlace F → DomWeight 2) (φ : TR.Sm F 2) : Prop :=
  TR.IsCuspForm φ ∧ ∀ v, TR.Eop v 0 1 φ - TR.Eop v 1 0 φ = (Complex.I * (kw lam v : ℂ)) • φ ∧
    TR.Eop v 0 0 φ - TR.Eop v 1 1 φ = Complex.I • (TR.Eop v 0 1 φ + TR.Eop v 1 0 φ) ∧
    ∀ u : ℂ, TR.cap v u φ = (((GlobalTheory.UnitaryBC.infOfWeight (lam v)).map Neg.neg).map (u + ·)).prod • φ
def HoloOcc (lam : InfinitePlace F → DomWeight 2) (τ : SmIrr (GL (Fin 2) (Af F))) : Prop :=
  ∃ f : τ.V →ₗ[ℂ] TR.Sm F 2, f ≠ 0 ∧ (∀ x, IsHolo lam (f x)) ∧ ∀ g x, f (τ.ρ g x) = TR.finRep F 2 g (f x)
end GlobalTheory.TfJl


