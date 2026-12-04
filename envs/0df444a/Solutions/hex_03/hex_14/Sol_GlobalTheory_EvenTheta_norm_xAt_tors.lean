-- Prove2me | solution 1 for GlobalTheory.EvenTheta.norm_xAt_tors
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T18:54:34.720551+00:00
-- url     : https://prove2.me/submissions/f951ff25-d202-4669-8262-a8fd460b5970

import Mathlib
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_fd.hex_91.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowerSeriesSupNormMulPadicComplex
import Definitions.hex_f9.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicComplexIntegralBoundedSeriesLaws
import Definitions.hex_b8.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoeffNormLeOneOfIsogenySeriesIdentitiesStatement
import Definitions.hex_97.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExpMvNegLogMvMul
import Definitions.hex_d5.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TaylorSeriesInParameterRescaleOfAlgebraic
import Definitions.hex_00.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SigmaStarSquareQuotientInModelParameterStatement
import Definitions.hex_13.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntSerOfIsWq
import Definitions.hex_19.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvenThetaTwoTorsionBasicProperties
import Definitions.hex_b3.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsogenyFibresEvenThetaSigmaStarSquareQuotientStatement
import Definitions.hex_54.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AlgebraicTaylorTorsionTranslateEvenThetaStatement
import Definitions.hex_9c.hex_26.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvenThetaTranslateSqEqSigmaStarStatement
import Definitions.hex_ca.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvenThetaDoubleTranslateMulStatement
import Definitions.hex_6c.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTraceOneEvenNormUnitAtTwoStatement
import Definitions.hex_ac.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralJAndAlgebraicData
import Definitions.hex_0e.hex_78.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaTaylorCoeffAlgebraicAndConjugate
import Definitions.hex_34.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaTorsionTranslateIntegralSeriesStatement
import Definitions.hex_66.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaPointsIntegralNormConjugateLawsStatement
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_0a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableSqTh
import Definitions.hex_4f.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaFunctionsOverTwoUnitAndIntegral
import Theorems.hex_41.hex_df.Thm_GlobalTheory_EvenTheta_lamC_mul
import Theorems.hex_5a.hex_2c.Thm_GlobalTheory_EvenTheta_IntSer_mul
import Theorems.hex_1f.hex_e4.Thm_GlobalTheory_EvenTheta_BddSer_mul
import Theorems.hex_0b.hex_60.Thm_GlobalTheory_EvenTheta_int_C
import Theorems.hex_a2.hex_ce.Thm_GlobalTheory_EvenTheta_int_line
import Theorems.hex_ea.hex_2c.Thm_GlobalTheory_EvenTheta_atU_mul
import Theorems.hex_bb.hex_70.Thm_GlobalTheory_EvenTheta_atU_smul
import Theorems.hex_36.hex_2f.Thm_GlobalTheory_EvenTheta_atU_sqTh
import Theorems.hex_b9.hex_38.Thm_GlobalTheory_EvenTheta_tors_laQ
import Theorems.hex_fb.hex_cb.Thm_GlobalTheory_EvenTheta_tors_neg
import Theorems.hex_2a.hex_c8.Thm_GlobalTheory_EvenTheta_exists_tau
import Theorems.hex_47.hex_8d.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_mul
import Theorems.hex_9e.hex_14.Thm_Formalism_FG_InjVAux_Good_mul
import Theorems.hex_17.hex_2f.Thm_Formalism_FG_InjVAux_HasOrd_mul
import Theorems.hex_b2.hex_6e.Thm_Formalism_FG_InvIntVAux_Low_mul
import Theorems.hex_5f.hex_1e.Thm_Formalism_G_LogCR_Agree_mul
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_58.hex_0f.Thm_Formalism_HermitianLattices_ExpSeriesBivariate_ExpSeriesAddition_CT_mul
import Theorems.hex_61.hex_81.Thm_Formalism_HermitianLattices_ExpSeriesBivariate_ExpSeriesAddition_Low_mul
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_7b.hex_47.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_mul
import Theorems.hex_0a.hex_47.Thm_Formalism_L2_Th1_E_AnaSysW_Rd_mul
import Theorems.hex_30.hex_54.Thm_Formalism_L2_Th1_E_AnaSys_Rd_mul
import Theorems.hex_33.hex_62.Thm_Formalism_L2_Th1_E_TransW_Sim_mul
import Theorems.hex_13.hex_76.Thm_Formalism_L2_Th1_F_TaylorWp_T_mul
import Theorems.hex_80.hex_95.Thm_Formalism_L2_Th1_F_Universal_IsU_mul
import Theorems.hex_ba.hex_3d.Thm_Formalism_LT_CoeffP_Bd_mul
import Theorems.hex_b7.hex_dd.Thm_Formalism_LT_InvIntP_Low_mul
import Theorems.hex_88.hex_3a.Thm_Formalism_LT_LTL_Cong_mul
import Theorems.hex_b2.hex_88.Thm_Formalism_LT_LTL_Near_mul
import Theorems.hex_70.hex_47.Thm_Formalism_MainNotions_GL3Columns_IsRatU_mul
import Theorems.hex_67.hex_1d.Thm_Formalism_MainNotions_ShortIntervalPrimes_zero_ne_one
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_08.hex_e3.Thm_Formalism_PairingDivisionLocalBalance_GeV_mul
import Theorems.hex_a7.hex_05.Thm_GlobalTheory_ConjPoint_IsConj_mul
import Theorems.hex_ad.hex_00.Thm_GlobalTheory_CurveLattice_exists_tau
import Theorems.hex_1e.hex_ba.Thm_GlobalTheory_EvenTheta_DatumBasic_datum_basic
import Theorems.hex_f0.hex_f9.Thm_GlobalTheory_EvenTheta_IsLat_sqTh_mul
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_d8.hex_43.Thm_GlobalTheory_HasUnitLeadingExpansion_mul
import Theorems.hex_fc.hex_da.Thm_GlobalTheory_JetConj_JetRel_mul
import Theorems.hex_1d.hex_c8.Thm_GlobalTheory_ThetaPar_tors_neg
import Theorems.hex_46.hex_11.Thm_GlobalTheory_ThetaParam_lamC_mul
import Theorems.hex_32.hex_12.Thm_PI_ExpIntWProof_Key_Fx_mul
import Theorems.hex_d9.hex_d0.Thm_ReciprocityTheory_ChartRestriction_L1_Cg_mul
import Theorems.hex_51.hex_a4.Thm_ReciprocityTheory_ChartRestriction_L1_CoeffIn_mul
import Theorems.hex_eb.hex_9c.Thm_ReciprocityTheory_ChartRestriction_L1_Conv_mul
import Theorems.hex_65.hex_52.Thm_ReciprocityTheory_ChartRestriction_L1_IsMF_mul
import Theorems.hex_e0.hex_5f.Thm_ReciprocityTheory_ChartRestriction_L1_LeadAt_mul
import Theorems.hex_0f.hex_9e.Thm_ReciprocityTheory_ChartRestriction_L1_LowUnit_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.EvenTheta
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.EvenTheta
variable {g : GL3Theta.G1 2} {t₀ : ℂ} (hok : g.Ok) (hlat : IsLat g.abelian₂) (hdisc : TaylorLogMetric.discr g.abelian₂ = 1)
  (h2 : g2 g.abelian₂ ∈ Qbar) (h3 : g3 g.abelian₂ ∈ Qbar)
  (hwp : ∀ t, InRationalLattice g.abelian₂ t → t ∉ g.abelian₂ → wpF g.abelian₂ t ∈ Qbar)
  (halg : ∀ x, InRationalLattice g.abelian₂ x → AlgEnt (U1 g.abelian₂ x (sgStar g.abelian₂)))
  (hnm : t₀ ∉ g.abelian₂) (htwo : 2 * t₀ ∈ g.abelian₂)
variable (htr : ∀ t : ℂ, GL3Theta.Tors1 2 g.abelian₂ t →
      IntegralMv ((ePhi1 g.lam g.abelian₂ g.C g.wq)⁻¹ * g.atU (U1 g.abelian₂ t (sgStar g.abelian₂))) ∧
      ‖PowerSeries.constantCoeff (g.atU (U1 g.abelian₂ t (sgStar g.abelian₂)))‖ = 1)
include hok hlat hdisc h2 h3 hwp halg htr
namespace GlobalTheory.EvenTheta
theorem _root_.solution {t : ℂ} (ht : GL3Theta.Tors1 2 g.abelian₂ t) : ‖xAt g t‖ ≤ 1 := by
  obtain ⟨-, hw, -, hE, -⟩ := GlobalTheory.EvenTheta.DatumBasic.datum_basic 2 g hok hlat h2 h3 hdisc
  obtain ⟨τ, a1, -, a3, a4, a5⟩ := exists_tau hok hlat hdisc h2 h3 halg htr ht
  obtain ⟨τ', b1, -, b3, b4, b5⟩ := exists_tau hok hlat hdisc h2 h3 halg htr (tors_neg ht)
  obtain ⟨c1, c2⟩ := atU_sqTh hok hlat h2 h3 hwp halg ht.1 (tors_laQ ht)
  have e := (atU_smul g (mul_mem a3 b3) c1).2
  rw [funext (hlat.sqTh_mul ht.1), (atU_mul g (halg _ (tors_laQ ht)) (halg _ (tors_laQ (tors_neg ht)))).2,
    a5, b5, c2, lamC_mul _ a3 b3] at e
  set c := lamC g.lam (U1 g.abelian₂ t (sgStar g.abelian₂) 0) * lamC g.lam (U1 g.abelian₂ (-t) (sgStar g.abelian₂) 0) with hc
  have hc1 : ‖c‖ = 1 := by rw [hc, norm_mul, a4, b4, one_mul]
  have hc0 : c ≠ 0 := by intro h; rw [h, norm_zero] at hc1; exact zero_ne_one hc1
  have hE0 : ePhi1 g.lam g.abelian₂ g.C g.wq ≠ 0 := by intro h; rw [h, map_zero] at hE; exact zero_ne_one hE
  have e2 : lineSer g.wq⁻¹ (xAt g t) = PowerSeries.C c⁻¹ * (τ * τ') := by
    have hcc : PowerSeries.C c⁻¹ * PowerSeries.C c = 1 := by rw [← map_mul, inv_mul_cancel₀ hc0, map_one]
    refine mul_left_cancel₀ (pow_ne_zero 2 hE0) ?_
    linear_combination (-PowerSeries.C c⁻¹) * e -
      (ePhi1 g.lam g.abelian₂ g.C g.wq ^ 2 * lineSer g.wq⁻¹ (xAt g t)) * hcc
  rw [← int_line hw, e2]
  exact (int_C (by rw [norm_inv, hc1, inv_one])).mul (a1.mul b1)
end GlobalTheory.EvenTheta
