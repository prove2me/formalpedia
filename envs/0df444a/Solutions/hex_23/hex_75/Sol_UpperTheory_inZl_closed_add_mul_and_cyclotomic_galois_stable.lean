-- Prove2me | solution 1 for UpperTheory.inZl_closed_add_mul_and_cyclotomic_galois_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T17:27:27.355387+00:00
-- url     : https://prove2.me/submissions/3e6ab325-b3bb-4270-b6f7-cf10b60a2a38

import Definitions.hex_72.hex_da.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_SiegelFixedPoints_IsThBIff
import Definitions.hex_d2.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsLamOfLSmulIff
import Definitions.hex_af.hex_00.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_EisensteinModularTowers_InZlClosedAddMulAndCyclotomicGaloisStable
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_54.hex_40.Thm_Formalism_CyclotomicNorms_CycleTypeFiniteOrder_pow_mem
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_bd.hex_8d.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_key
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_a6.hex_4f.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_pow_mem
import Theorems.hex_d3.hex_68.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_pow_mem
import Theorems.hex_21.hex_75.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_key
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_92.hex_47.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_key
import Theorems.hex_3b.hex_81.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mul_mem
import Theorems.hex_40.hex_31.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mul_mem
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_e3.hex_1d.Thm_Formalism_FourierDecayAlt_P_S3x8_key
import Theorems.hex_af.hex_02.Thm_Formalism_FourierDecayAlt_P_SkewHermitianParts_pow_mem
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_6a.hex_e2.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_key
import Theorems.hex_3b.hex_c3.Thm_Formalism_FourierDecayAlt_P_WordNormLpLemmas_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_61.hex_57.Thm_Formalism_G0_AllButLESmithP_key
import Theorems.hex_89.hex_2b.Thm_Formalism_G0_TopsConditionalProbabilityWindows_key
import Theorems.hex_d9.hex_d5.Thm_Formalism_GM_DimensionMonotonicity_GlW_pow_mem
import Theorems.hex_b5.hex_35.Thm_Formalism_HermitianLattices_Ext_L3_HU_pow_mem
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_42.hex_7f.Thm_Formalism_IndefR_Cx_CxData_HeckeRowsC_key
import Theorems.hex_30.hex_58.Thm_Formalism_IndefR_Cx_CxData_HeckeWC_key
import Theorems.hex_07.hex_a4.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_TTyp_key
import Theorems.hex_a5.hex_e7.Thm_Formalism_L2_GlobalTheoryTheory_FamCol_ColFacts_elim
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_b4.hex_66.Thm_Formalism_L2_SG_Pf_NcVal_TrW_mul_mem
import Theorems.hex_41.hex_26.Thm_Formalism_L2_SG_Pf_NcVal_VolUTr_TrW_mul_mem
import Theorems.hex_e0.hex_4d.Thm_Formalism_L2_SG_Pf_RedBasicsPf_natCast_mem
import Theorems.hex_bb.hex_5b.Thm_Formalism_L2_SG_Pf_SlabCount_LeviAlg_key
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_88.hex_29.Thm_Formalism_L2_Th1_A_IsDer_map_natCast
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key
import Theorems.hex_a7.hex_81.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_natCast_mem
import Theorems.hex_9c.hex_78.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_comap
import Theorems.hex_d1.hex_07.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpTieAlg_key
import Theorems.hex_9f.hex_09.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hF
import Theorems.hex_e2.hex_ed.Thm_Formalism_MainNotions_product_first_zeroth_parts_FreeT_key
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_9a.hex_82.Thm_Formalism_Q3_CMRootsOfUnity_not_dvd_one
import Theorems.hex_4d.hex_72.Thm_Formalism_ResultantValuation_AdjugateJacobi_key
import Theorems.hex_55.hex_01.Thm_Formalism_landauIteratedDerivatives_key
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_9a.hex_ca.Thm_GlobalTheory_DatAtCheck_natCast_mem
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_Fc_RowL_elim
import Theorems.hex_aa.hex_3a.Thm_GlobalTheory_Fc_Row_elim
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_79.hex_d3.Thm_GlobalTheory_FrobInj_pow_mem
import Theorems.hex_ff.hex_45.Thm_GlobalTheory_GLp_ParLabel_key
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_4b.hex_6a.Thm_GlobalTheory_LevelPoints_natCast_mem
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_1d.hex_5e.Thm_GlobalTheory_SS_OrdProd_InSpan_closure
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_1d.hex_b4.Thm_GlobalTheory_ShFam_KeySec_pow_mem
import Theorems.hex_9f.hex_3e.Thm_GlobalTheory_SplitCentral_hmul
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_cb.hex_b1.Thm_GlobalTheory_SymLin_Rep_out
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_9b.hex_d7.Thm_MassDataMassesW_NLev_key
import Theorems.hex_73.hex_94.Thm_PI_ET_HornW_key
import Theorems.hex_83.hex_84.Thm_PI_OmFibreUniq_W_SdCore_key
import Theorems.hex_98.hex_66.Thm_PI_PolynomialProperness_GN_mul_mem
import Theorems.hex_18.hex_d3.Thm_PI_QuotSetU_UnitaryGroupMassFormula_SW_pow_mem
import Theorems.hex_ad.hex_e3.Thm_PI_StabSplit_UnipW_key
import Theorems.hex_eb.hex_f9.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_key
import Theorems.hex_2c.hex_0f.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SquareIntegrabilityOnOrbit_key
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ef.hex_df.Thm_WlocSk_Grp_mul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups Matrix
open GlobalTheory.KZ GlobalTheory.K4 GlobalTheory.Glue GlobalTheory.KummerEisensteinGalois UpperTheory.Kd.L
namespace UpperTheory
theorem _root_.solution :
    ∀ {Ω : Type} [Field Ω] [Algebra ℚ Ω] (ε : Ω →+* ℂ) (l n : ℕ) [Fact l.Prime], (∀ k : ℕ, InZl ε l n (k : Ω)) ∧ (∀ F G : Ω, InZl ε l n F → InZl ε l n G → InZl ε l n (F + G)) ∧ (∀ F G : Ω, InZl ε l n F → InZl ε l n G → InZl ε l n (F * G)) ∧ ∀ (s : Ω ≃ₐ[ℚ] Ω) (k : ℕ), s (zt ε l n) = zt ε l n ^ k → ∀ F : Ω, InZl ε l n F → InZl ε l n (s F) := by
  intro Ω _ _ ε l n hl
  have hp : l.Prime := hl.out
  have hmul : ∀ D E : ℕ, ¬ l ∣ D → ¬ l ∣ E → ¬ l ∣ D * E := fun D E hD hE h =>
    ((Nat.Prime.dvd_mul hp).1 h).elim hD hE
  refine ⟨fun k => ⟨1, hp.not_dvd_one, ?_⟩, ?_, ?_, ?_⟩
  · rw [Nat.cast_one, one_mul]
    exact natCast_mem _ k
  · rintro F G ⟨D, hD, hF⟩ ⟨E, hE, hG⟩
    refine ⟨D * E, hmul D E hD hE, ?_⟩
    have h : ((D * E : ℕ) : Ω) * (F + G) = (E : Ω) * ((D : Ω) * F) + (D : Ω) * ((E : Ω) * G) := by
      push_cast; ring
    rw [h]
    exact add_mem (mul_mem (natCast_mem _ E) hF) (mul_mem (natCast_mem _ D) hG)
  · rintro F G ⟨D, hD, hF⟩ ⟨E, hE, hG⟩
    refine ⟨D * E, hmul D E hD hE, ?_⟩
    have h : ((D * E : ℕ) : Ω) * (F * G) = ((D : Ω) * F) * ((E : Ω) * G) := by
      push_cast; ring
    rw [h]
    exact mul_mem hF hG
  · rintro s k hs F ⟨D, hD, hF⟩
    refine ⟨D, hD, ?_⟩
    have key : ∀ y ∈ Subring.closure ({zt ε l n} : Set Ω), s y ∈ Subring.closure ({zt ε l n} : Set Ω) := by
      intro y hy
      have hle : Subring.closure ({zt ε l n} : Set Ω) ≤
          (Subring.closure ({zt ε l n} : Set Ω)).comap (s : Ω →+* Ω) := by
        rw [Subring.closure_le, Set.singleton_subset_iff]
        show s (zt ε l n) ∈ Subring.closure ({zt ε l n} : Set Ω)
        rw [hs]
        exact pow_mem (Subring.subset_closure (Set.mem_singleton _)) k
      exact hle hy
    have h := key _ hF
    rwa [map_mul, map_natCast] at h
end UpperTheory
