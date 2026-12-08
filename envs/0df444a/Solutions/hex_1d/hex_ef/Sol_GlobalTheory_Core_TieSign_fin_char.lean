-- Prove2me | solution 1 for GlobalTheory.Core.TieSign.fin_char
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T00:03:01.184857+00:00
-- url     : https://prove2.me/submissions/6ea0bdb3-28a5-4786-ba47-55735a538b54

import Mathlib
import Definitions.hex_0b.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ThetaIdentityOfMapsAll
import Definitions.hex_f2.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChainParSucc
import Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_1f.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_KerJoinS
import Definitions.hex_14.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_I0M
import Definitions.hex_8a.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceCharacterConductorIntegers
import Definitions.hex_d3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteAdeleStrongApproximationModNat
import Definitions.hex_e0.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TransportedFiniteCharacterInverseExpTrace
import Definitions.hex_30.hex_87.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_InfFam
import Definitions.hex_7f.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CexpTwoPiINegInvNatSmulAddStar
import Theorems.hex_72.hex_a4.Thm_P2M_GlobalTheory_Core_TieSign_trace_tmul__c8b555b26113
import Theorems.hex_aa.hex_e5.Thm_GlobalTheory_Core_TieSign_tmul_mem_int
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_2c.hex_26.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_add
import Theorems.hex_78.hex_53.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_zero
import Theorems.hex_3c.hex_c9.Thm_Formalism_FourierDecayAlt_P_CapelliCoordinates_Sup_add
import Theorems.hex_e8.hex_6a.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_add
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_ad.hex_27.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_pi
import Theorems.hex_a8.hex_67.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_add
import Theorems.hex_8a.hex_08.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_MemM_add
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_cf.hex_30.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_add
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_1f.hex_08.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPolyS_add
import Theorems.hex_d0.hex_b6.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_zero
import Theorems.hex_65.hex_44.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_add
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_7d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_add
import Theorems.hex_5b.hex_a6.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_add
import Theorems.hex_0d.hex_25.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_add
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_b2.hex_ac.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_add
import Theorems.hex_9d.hex_96.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CW_add
import Theorems.hex_e0.hex_37.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_add
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_3b.hex_81.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mul_mem
import Theorems.hex_40.hex_31.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mul_mem
import Theorems.hex_dd.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_add
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_61.hex_ae.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_add
import Theorems.hex_b7.hex_48.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_add
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_1c.hex_aa.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_add
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_81.hex_78.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_add
import Theorems.hex_60.hex_43.Thm_Formalism_FourierDecayAlt_P_Qx6_IntJ_add
import Theorems.hex_43.hex_49.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_add
import Theorems.hex_ff.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_add
import Theorems.hex_37.hex_a1.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_add
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr
import Theorems.hex_97.hex_a9.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_zero
import Theorems.hex_36.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_add
import Theorems.hex_55.hex_70.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_add
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_ab.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_zero
import Theorems.hex_e7.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_Rep_zero
import Theorems.hex_e0.hex_d0.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_add
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_44.hex_be.Thm_Formalism_L2_SG_AdBridge_tauF_tmul
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_a5.hex_ad.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_add
import Theorems.hex_75.hex_50.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_zero
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero
import Theorems.hex_38.hex_65.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_add
import Theorems.hex_8d.hex_d0.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_zero
import Theorems.hex_ac.hex_fa.Thm_Formalism_PairingDivisionLocalBalance_GeV_add
import Theorems.hex_c1.hex_5e.Thm_GlobalTheory_AdLat_strong_approximation_mod_nat
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_ConjPoint_IsConj_add
import Theorems.hex_a1.hex_59.Thm_GlobalTheory_Cont_CoeffAt_add
import Theorems.hex_cf.hex_16.Thm_GlobalTheory_Cont_HolValueAt_add
import Theorems.hex_ea.hex_74.Thm_GlobalTheory_Cont_IsExtAt_add
import Theorems.hex_e2.hex_1d.Thm_GlobalTheory_Cont_ValueAt_add
import Theorems.hex_8a.hex_70.Thm_GlobalTheory_Eis_CosetConv_add
import Theorems.hex_c4.hex_0e.Thm_GlobalTheory_Eis_EisCoeffAt_add
import Theorems.hex_67.hex_ee.Thm_GlobalTheory_Eis_EisValueAt_add
import Theorems.hex_b0.hex_79.Thm_GlobalTheory_Eis_IsEisFamily_add
import Theorems.hex_a4.hex_48.Thm_GlobalTheory_Grow_IsQuotIntL1_add
import Theorems.hex_49.hex_5d.Thm_GlobalTheory_Grow_IsQuotIntL1_zero
import Theorems.hex_61.hex_dd.Thm_GlobalTheory_Grow_ModGrowthExp_add
import Theorems.hex_e3.hex_a4.Thm_GlobalTheory_Grow_ModGrowth_add
import Theorems.hex_0c.hex_49.Thm_GlobalTheory_Grow_RapidDec_add
import Theorems.hex_72.hex_cc.Thm_GlobalTheory_Grow_RapidDec_zero
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_18.hex_86.Thm_GlobalTheory_JetConj_JetRel_congr
import Theorems.hex_92.hex_a2.Thm_GlobalTheory_JetConj_JetRel_zero
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_3b.hex_50.Thm_GlobalTheory_OpTrace_IsTraceClass_add
import Theorems.hex_e7.hex_e9.Thm_GlobalTheory_Orb_HasOrbInt_add
import Theorems.hex_ed.hex_4f.Thm_GlobalTheory_SplitHecke_IntM_add
import Theorems.hex_b1.hex_11.Thm_GlobalTheory_St_G_psiEinf_eq_exp_trace
import Theorems.hex_9a.hex_a2.Thm_GlobalTheory_ThetaConj_CjF_add
import Theorems.hex_ad.hex_87.Thm_GlobalTheory_ThetaConj_CjF_zero
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
import Theorems.hex_98.hex_66.Thm_PI_PolynomialProperness_GN_mul_mem
import Theorems.hex_6e.hex_49.Thm_PI_UnitaryGroupMassFormula_PolyCoef_IsPD_add
import Theorems.hex_1b.hex_02.Thm_PI_UnitaryGroupMassFormula_PolyCoef_Sep_add
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.Core.Rk GlobalTheory.Core.Mi
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.TieSign
open Formalism.L2.SG.AdBridge Formalism.L2.SG.InstExistsPf
variable (I : Formalism.MainNotions.S.AutInst)
namespace GlobalTheory.Core.TieSign
theorem _root_.solution (ψ : AddChar (AF I.F) ℂ)
    (hψr : ∀ x : I.F, ψ (pairA I.F 0 (algebraMap I.F (Formalism.MainNotions.S.Af I.F) x)) =
      Complex.exp (2 * Real.pi * Complex.I * ((Algebra.trace ℚ I.F x : ℚ) : ℂ)))
    (hψi : ∀ β ∈ Formalism.UG.intAd I.F, ψ (pairA I.F 0 β) = 1)
    (psiEf : I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F → ℂ)
    (hadd : ∀ x y, psiEf (x + y) = psiEf x * psiEf y)
    (hint : ∀ x ∈ IntAf I.F I.E, psiEf x = 1)
    (hrat : ∀ x : I.E, psiEf (Formalism.UG.inclE (F := I.F) (Formalism.MainNotions.S.Af I.F) x) * psiEinf I x = 1)
    (y : AF I.F ⊗[I.F] I.E) :
    ψ (pairA I.F 0 (Algebra.trace (AF I.F) (AF I.F ⊗[I.F] I.E) y).2) = psiEf (tauF I (-y)) := by
  have padd : ∀ α β : Formalism.MainNotions.S.Af I.F, ψ (pairA I.F 0 (α + β)) = ψ (pairA I.F 0 α) * ψ (pairA I.F 0 β) := by
    intro α β
    rw [← AddChar.map_add_eq_mul]
    congr 1
    exact Prod.ext (add_zero _).symm rfl
  induction y using TensorProduct.induction_on with
  | zero =>
    rw [map_zero, neg_zero, map_zero, hint 0 (zero_mem _)]
    exact hψi 0 (zero_mem _)
  | add x y hx hy =>
    rw [map_add, neg_add, map_add, hadd, ← hx, ← hy, ← padd]
    rfl
  | tmul a x =>
    obtain ⟨N, s, hN0, hs⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ I.E).2
      (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x)).exists_nsmul_eq (𝓞 I.E)
    have hN : IsIntegral ℤ (N • x) := by rw [hs]; exact s.2
    obtain ⟨a0, β, hβ, hab⟩ := (GlobalTheory.AdLat.strong_approximation_mod_nat I.F N (Nat.pos_of_ne_zero hN0)).1 a.2
    have hβ' : β ∈ Formalism.UG.intAd I.F := hβ
    have e1 : (Algebra.trace (AF I.F) (AF I.F ⊗[I.F] I.E) (a ⊗ₜ[I.F] x)).2 =
        algebraMap I.F (Formalism.MainNotions.S.Af I.F) (Algebra.trace I.F I.E (a0 • x)) +
          β * algebraMap I.F (Formalism.MainNotions.S.Af I.F) (Algebra.trace I.F I.E (N • x)) := by
      rw [trace_tmul']
      show a.2 * algebraMap I.F (Formalism.MainNotions.S.Af I.F) (Algebra.trace I.F I.E x) = _
      rw [hab, map_smul, map_nsmul, map_nsmul, smul_eq_mul, map_mul, add_mul, smul_mul_assoc, mul_smul_comm]
    have e2 : tauF I (-(a ⊗ₜ[I.F] x)) =
        Formalism.UG.inclE (F := I.F) (Formalism.MainNotions.S.Af I.F) (-(a0 • x)) + -((N • x) ⊗ₜ[I.F] β) := by
      rw [map_neg, tauF_tmul, hab, TensorProduct.tmul_add, neg_add, map_neg]
      congr 2
      · rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul]
        rfl
      · rw [← Nat.cast_smul_eq_nsmul I.F, ← Nat.cast_smul_eq_nsmul I.F, TensorProduct.smul_tmul]
    have hti : algebraMap I.F (Formalism.MainNotions.S.Af I.F) (Algebra.trace I.F I.E (N • x)) ∈ Formalism.UG.intAd I.F := by
      have h := Algebra.isIntegral_trace (L := I.F) hN
      intro v
      exact IsDedekindDomain.HeightOneSpectrum.coe_mem_adicCompletionIntegers (K := I.F) v (⟨_, h⟩ : 𝓞 I.F)
    rw [e1, e2, padd, hadd, hψi _ (mul_mem hβ' hti), hint _ (neg_mem (tmul_mem_int I hN hβ')), hψr, Algebra.trace_trace,
      eq_inv_of_mul_eq_one_left (hrat _), GlobalTheory.St.G.psiEinf_eq_exp_trace, ← Complex.exp_neg, map_neg]
    congr 2
    push_cast
    ring
end GlobalTheory.Core.TieSign
