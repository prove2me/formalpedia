-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UnitarySide.s2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T19:46:20.278316+00:00
-- url     : https://prove2.me/submissions/0bb43cb2-a87b-4042-beba-eb5f25be8f94

import Mathlib
import Definitions.hex_f1.hex_59.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_TwistedConjugationNorms_LocalMatchingOfAssemblyHypotheses
import Definitions.hex_d0.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantCosetTwistedConjugacy
import Definitions.hex_e5.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryLevelSubgroupProperties
import Definitions.hex_12.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularTwistedOrbitLocalFiniteness
import Definitions.hex_9a.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharpolyConjDiagonal
import Theorems.hex_5b.hex_19.Thm_GlobalTheory_CompanionTheory_UnitarySide_hasVals_conj_diag
import Theorems.hex_23.hex_dc.Thm_CCRuleCW_main
import Theorems.hex_6c.hex_75.Thm_CrisExtension_Bridge_CrisLoc_CrisExtensionLemmas_main
import Theorems.hex_76.hex_ae.Thm_Formalism_BranchingDeterminantCap_OrthogonalSumAlt_main
import Theorems.hex_36.hex_78.Thm_Formalism_DivisionValues_ReductionFirst_main
import Theorems.hex_3b.hex_42.Thm_Formalism_FourierDecayAlt_P_A6x7_Hess_main
import Theorems.hex_1c.hex_2f.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_main
import Theorems.hex_08.hex_11.Thm_Formalism_FourierDecayAlt_P_A6x7_Osc_main
import Theorems.hex_0c.hex_46.Thm_Formalism_FourierDecayAlt_P_A6x7_admitted_main
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_1c.hex_03.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_main
import Theorems.hex_1d.hex_02.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_Crit_main
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_b6.hex_e1.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_M4
import Theorems.hex_06.hex_4c.Thm_Formalism_FourierDecayAlt_P_PBJ_Asm_main
import Theorems.hex_3c.hex_70.Thm_Formalism_FourierDecayAlt_P_ProductIntervalFrames_main
import Theorems.hex_9e.hex_1e.Thm_Formalism_FourierDecayAlt_Q_Adapted_main
import Theorems.hex_b1.hex_bf.Thm_Formalism_FourierDecayAlt_Q_RttLevelZero_main
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_a5.hex_03.Thm_GlobalTheory_AbelianSumIdentityFirst_main
import Theorems.hex_e6.hex_a8.Thm_GlobalTheory_BesselChar_Unip_conj
import Theorems.hex_c0.hex_27.Thm_GlobalTheory_BoxSlice_main
import Theorems.hex_7e.hex_48.Thm_GlobalTheory_CharacterSumInverse_main
import Theorems.hex_d3.hex_09.Thm_GlobalTheory_CharpolyDvd_main
import Theorems.hex_76.hex_1b.Thm_GlobalTheory_ClearDenominatorsIntegral_main
import Theorems.hex_3a.hex_ea.Thm_GlobalTheory_ClosedFibreTerm_main
import Theorems.hex_be.hex_25.Thm_GlobalTheory_CompanionTheory_IwLevels_isOpen_iwU
import Theorems.hex_1b.hex_66.Thm_GlobalTheory_CompanionTheory_SuppCent_main
import Theorems.hex_b7.hex_e5.Thm_GlobalTheory_CompanionTheory_UnitaryContraction_main
import Theorems.hex_df.hex_27.Thm_GlobalTheory_CompanionTheory_UnitaryCorrection_main
import Theorems.hex_6b.hex_4d.Thm_GlobalTheory_CompanionTheory_UnitaryWitt_unitary_hyperbolic_basis
import Theorems.hex_2f.hex_c5.Thm_GlobalTheory_ConjAtPlace_main
import Theorems.hex_b8.hex_ec.Thm_GlobalTheory_CptTorus_main
import Theorems.hex_e4.hex_58.Thm_GlobalTheory_CubeTop_main
import Theorems.hex_a7.hex_64.Thm_GlobalTheory_DeterminantSimpLemma_main
import Theorems.hex_6a.hex_31.Thm_GlobalTheory_DoubleCosetIndicatorSum_main
import Theorems.hex_46.hex_4c.Thm_GlobalTheory_EtaChar_main
import Theorems.hex_52.hex_bf.Thm_GlobalTheory_ExtDiv_main
import Theorems.hex_06.hex_6d.Thm_GlobalTheory_FiniteFlatKilled_main
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_72.hex_a0.Thm_GlobalTheory_FrameBasic_main
import Theorems.hex_49.hex_cc.Thm_GlobalTheory_FramedForms_main
import Theorems.hex_7a.hex_5a.Thm_GlobalTheory_GaugeEx_HermMod_Scales_id
import Theorems.hex_7a.hex_d9.Thm_GlobalTheory_GermDiv_main
import Theorems.hex_ef.hex_ac.Thm_GlobalTheory_Grow_IsQuotIntL1_conj
import Theorems.hex_3a.hex_81.Thm_GlobalTheory_Grow_RapidDec_conj
import Theorems.hex_3a.hex_33.Thm_GlobalTheory_HeisComb_main
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_87.hex_89.Thm_GlobalTheory_IdemModTwo_SplitAt_conj
import Theorems.hex_43.hex_2e.Thm_GlobalTheory_IntegerShiftSingle_main
import Theorems.hex_6d.hex_18.Thm_GlobalTheory_IntegralCoord_main
import Theorems.hex_9e.hex_30.Thm_GlobalTheory_IntegralExpansionLocal_main
import Theorems.hex_1f.hex_37.Thm_GlobalTheory_IntegralExpansion_main
import Theorems.hex_02.hex_8f.Thm_GlobalTheory_IntegralMultiples_main
import Theorems.hex_dd.hex_17.Thm_GlobalTheory_IntegralPi_main
import Theorems.hex_41.hex_b8.Thm_GlobalTheory_IntertwinerCoprimeCharpoly_main
import Theorems.hex_3e.hex_f8.Thm_GlobalTheory_IntertwiningOperators_main
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_61.hex_f6.Thm_GlobalTheory_IsotropicVectorExistence_main
import Theorems.hex_a7.hex_06.Thm_GlobalTheory_IterationConvergence_main
import Theorems.hex_44.hex_6c.Thm_GlobalTheory_JR_EtFacts_main
import Theorems.hex_36.hex_80.Thm_GlobalTheory_JR_Et_CharpolySep_main
import Theorems.hex_15.hex_d3.Thm_GlobalTheory_JR_Et_Idem_main
import Theorems.hex_3b.hex_06.Thm_GlobalTheory_JR_HypJ_main
import Theorems.hex_fb.hex_e9.Thm_GlobalTheory_JR_LamBound_main
import Theorems.hex_07.hex_40.Thm_GlobalTheory_JR_NormInt_main
import Theorems.hex_ee.hex_59.Thm_GlobalTheory_JR_OrbitProper_main
import Theorems.hex_36.hex_8b.Thm_GlobalTheory_JR_ScaleHaarL_main
import Theorems.hex_07.hex_6a.Thm_GlobalTheory_JR_TildeTest_main
import Theorems.hex_97.hex_fc.Thm_GlobalTheory_JR_UnramInt_main
import Theorems.hex_1c.hex_58.Thm_GlobalTheory_JR_WeilQuad_GaussTrans_main
import Theorems.hex_ec.hex_26.Thm_GlobalTheory_JR_WeilQuad_LargeLattice_main
import Theorems.hex_71.hex_3f.Thm_GlobalTheory_KapOrb_PullInj_main
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_1b.hex_a3.Thm_GlobalTheory_LatVol_main
import Theorems.hex_ea.hex_5e.Thm_GlobalTheory_LatticeBoundedAction_main
import Theorems.hex_7b.hex_fe.Thm_GlobalTheory_LengthDualFunctional_main
import Theorems.hex_1f.hex_56.Thm_GlobalTheory_LengthQuotientSpanValuation_main
import Theorems.hex_a1.hex_0c.Thm_GlobalTheory_LevelOneIdeal_main
import Theorems.hex_0b.hex_60.Thm_GlobalTheory_LocFin_inf_le_cptPart
import Theorems.hex_40.hex_d7.Thm_GlobalTheory_LocFin_isCompact_map_conj
import Theorems.hex_a3.hex_3f.Thm_GlobalTheory_LocFin_isOpen_map_conj
import Theorems.hex_18.hex_21.Thm_GlobalTheory_LocFin_main
import Theorems.hex_de.hex_94.Thm_GlobalTheory_LocFin_relIndex_cptPart_ne_zero
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_cf.hex_f9.Thm_GlobalTheory_LocalNormBound_main
import Theorems.hex_a9.hex_f1.Thm_GlobalTheory_LocalNormNegOne_main
import Theorems.hex_49.hex_c9.Thm_GlobalTheory_LowerTriangularMul_main
import Theorems.hex_18.hex_aa.Thm_GlobalTheory_MatrixEntryBound_main
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_5f.hex_fd.Thm_GlobalTheory_MiscellaneousLemmas_main
import Theorems.hex_57.hex_17.Thm_GlobalTheory_NatMulMemUnitaryExistence_main
import Theorems.hex_98.hex_c6.Thm_GlobalTheory_NormOneProper_main
import Theorems.hex_dc.hex_b0.Thm_GlobalTheory_OrbitGrowth_main
import Theorems.hex_d8.hex_24.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_conj
import Theorems.hex_4f.hex_d7.Thm_GlobalTheory_PolynomialCoeffEq_main
import Theorems.hex_a4.hex_c2.Thm_GlobalTheory_PositiveFormRecursion_main
import Theorems.hex_6e.hex_fc.Thm_GlobalTheory_PowerTwoNormLowerBound_main
import Theorems.hex_c3.hex_b5.Thm_GlobalTheory_ProductLeftMaps_main
import Theorems.hex_94.hex_82.Thm_GlobalTheory_PullIntegral_main
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_8a.hex_d7.Thm_GlobalTheory_RootsOfUnityInjectiveInertiaEigenvalues_main
import Theorems.hex_fe.hex_2d.Thm_GlobalTheory_ScalarSigmaBasis_main
import Theorems.hex_c0.hex_6d.Thm_GlobalTheory_SliceModelT_main
import Theorems.hex_24.hex_34.Thm_GlobalTheory_SmoothForms_SecondKind_main
import Theorems.hex_6d.hex_df.Thm_GlobalTheory_SpanQuotientTensor_main
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_40.hex_d0.Thm_GlobalTheory_TargetStatementAlt_main
import Theorems.hex_e2.hex_86.Thm_GlobalTheory_ThetaConj_IsLat_conj
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_ThickDiv_main
import Theorems.hex_17.hex_5c.Thm_GlobalTheory_TwistBC_main
import Theorems.hex_24.hex_aa.Thm_GlobalTheory_UnitLemma_Desc_FieldIdem_map
import Theorems.hex_4d.hex_a3.Thm_GlobalTheory_UnitPairNorm_main
import Theorems.hex_aa.hex_f4.Thm_GlobalTheory_UnitValueExistence_main
import Theorems.hex_df.hex_ed.Thm_GlobalTheory_UpperUnipotentMul_main
import Theorems.hex_69.hex_30.Thm_GroundTheory_Automorphic_GLnLocal_isCompact_map_conj
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_50.hex_8c.Thm_MulPowEq_Bridge_CrisLoc_MulPowEqLemmas_main
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_55.hex_a3.Thm_P2M_GlobalTheory_ExistsNatMulIsIntegral__main_38cfb947c5e1
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_18.hex_76.Thm_P2M_GlobalTheory_UnitaryHeckeBaseChange_Comparison__conj_19ccfbdd0c08
import Theorems.hex_41.hex_5e.Thm_PI_IntAdCpctOpenWork_main
import Theorems.hex_00.hex_f7.Thm_PI_LocGlobInclWork_main
import Theorems.hex_00.hex_86.Thm_PI_QmLemDWork_main
import Theorems.hex_01.hex_de.Thm_PI_QmSandwichWork_main
import Theorems.hex_19.hex_3e.Thm_PI_QnWCellW_main
import Theorems.hex_9e.hex_0e.Thm_PI_UnitaryCorollaryDerivatives_CRH_main
import Theorems.hex_8a.hex_6c.Thm_PI_UnitaryGroupMassFormula_AdIndexEq_QRG_main
import Theorems.hex_8e.hex_64.Thm_PI_WeylForKWork_DimensionInduction_main
import Theorems.hex_67.hex_26.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_main
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj
import Theorems.hex_cb.hex_30.Thm_UpperTheory_Reformulated_B_SelectionLemmas_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial Matrix
open GlobalTheory.BCT GlobalTheory.UnitaryBC Formalism.UG
open PositivityTheory.Rg.Bc.ArchbcB.B.M4 PositivityTheory.Rg.Bc.ArchbcB.B.M4.Tw
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnitarySide
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.CompanionTheory.UnitarySide
theorem _root_.solution : P_contr_id → DiagonalConjDistinctValuations → Hilbert90InertPlace → P_iwU_facts → UnitaryHeckeSingleCoset := by
  intro hcontr _ _ hiw E _ _ _ hU w hw n b hb ϖ hϖ l hl γ hP
  have hyp : ∀ (y : Fin n → ℤ), StrictAnti y → ∀ δ : GLw n w, dcos n w (tdiag ϖ y) δ ≠ 0 →
      ∃ m ∈ iwGL n w, ∃ τ : GLw n w, ((∀ i j : Fin n, i ≠ j → τ.val i j = 0) ∧
        ∀ i, Valued.v (τ.val i i) = 1) ∧ m⁻¹ * δ * m = tdiag ϖ y * τ := by
    intro y hy δ hδ
    obtain ⟨m, hm, τ, hτ, e⟩ := hcontr w ϖ hϖ n y hy δ hδ
    exact ⟨m, hm, τ, hτ, e⟩
  obtain ⟨p₀, u, hu, hγ0, hsupp, hcpt⟩ :=
    GlobalTheory.CompanionTheory.SuppCent.main E hU w hw n b hb ϖ hϖ l hl hyp γ hP
  obtain ⟨-, hKc, -, -, -⟩ := hiw w hw n b hb ϖ l
  obtain ⟨-, -, hWc, -⟩ := GlobalTheory.CompanionTheory.UnitaryWitt.unitary_hyperbolic_basis E hU w hw n b hb
  have hle : cptPart (twCent (MonoidHom.id (UL n w)) γ) ≤ (iwU n w b).map (MulAut.conj p₀).toMonoidHom := by
    rw [hcpt]
    exact inf_le_right
  refine ⟨⟨p₀, fun p => ?_, hle⟩, fun x => ⟨?_, ?_⟩, ?_⟩
  · exact hsupp p
  · exact GlobalTheory.LocFin.inf_le_cptPart _ _ (GlobalTheory.LocFin.isCompact_map_conj _ hKc x)
  · exact GlobalTheory.LocFin.relIndex_cptPart_ne_zero _ _ _
      (GlobalTheory.LocFin.isOpen_map_conj _ (GlobalTheory.CompanionTheory.IwLevels.isOpen_iwU n w b) x)
      (GlobalTheory.LocFin.isCompact_map_conj _ hWc p₀) hle
  · have hγ : γ.1 = (p₀.1 * b) * GlobalTheory.SmGL.diagT (w.adicCompletion E) (Fin n) u * (p₀.1 * b)⁻¹ := by
      have e : γ.1 = p₀.1 * (p₀⁻¹ * γ * p₀).1 * p₀.1⁻¹ := by
        change γ.1 = p₀.1 * (p₀.1⁻¹ * γ.1 * p₀.1) * p₀.1⁻¹
        group
      rw [e, hγ0]
      group
    exact hasVals_conj_diag w n _ u _ hu _ hγ
end GlobalTheory.CompanionTheory.UnitarySide
