-- Prove2me | solution 1 for GlobalTheory.Core.Deg.AtRecord.ratio_ranks
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T06:08:27.607863+00:00
-- url     : https://prove2.me/submissions/60527bb4-2f4b-4f7c-8941-9e56abe0b2e8

import Mathlib
import Definitions.hex_82.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RowsPtAt
import Definitions.hex_bd.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CollSBound
import Definitions.hex_94.hex_a7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LoopEvaluationThresholdZero
import Definitions.hex_bc.hex_e8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_DegenerateConstant
import Definitions.hex_d7.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LoopTerm
import Definitions.hex_64.hex_0e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyStatementOfItemsFourSeven
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_61.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BranchingAndRankConstants
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_00.hex_d8.Def_Development_AbelianVarietyTheory_Statements_DiscreteSeriesShifts_ThmBpDS
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_ed.hex_72.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__FormalDegreeCompactDualIff_d708c1b4fa6cfda8
import Definitions.hex_0f.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_DiscreteSeriesDegreeBound
import Definitions.hex_e4.hex_4a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_FamilyStatementOfAbsAndVandermonde
import Definitions.hex_67.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SettingBlocks
import Definitions.hex_50.hex_cf.Def_Formalism_HermitianCurvature_BesselNonvanishingReduction
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_6a.hex_91.Def_Formalism_HermitianCurvature_HeisenbergConjugationMeasurePreserving
import Definitions.hex_86.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LevelPrimeSplitsCompletelyInCmField
import Definitions.hex_07.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FinprodPlacesOverTypePrimesSplit
import Definitions.hex_67.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalIndicesColumnRowLevelsExact
import Definitions.hex_a7.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StdLatIsOrthoLatticeAndMassProperties
import Definitions.hex_03.hex_58.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProdSubEqProdFactorial
import Definitions.hex_ce.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowHCParameterIsHCParamAndFormalDegreePos
import Definitions.hex_e0.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsFdegSmulOfIsDS
import Definitions.hex_91.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDiscreteSeriesFormalDegreeProduct
import Definitions.hex_75.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MassRatioStatement
import Definitions.hex_59.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowsRawMassAndGenusMass
import Definitions.hex_cd.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ElementarySizeBoundsOfSizeHypotheses
import Definitions.hex_df.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsThresholdCriticalLevelLowerBoundStatement
import Definitions.hex_4f.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RowColumnShapeOfWindowDataWidthGeOne
import Definitions.hex_e7.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalizedFormalDegreeEqVandermondeOfSizesStatement
import Definitions.hex_c4.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmallOnUnivUnconditional
import Theorems.hex_fa.hex_87.Thm_GlobalTheory_Core_Deg_AtRecord_m_eq
import Theorems.hex_79.hex_84.Thm_GlobalTheory_Core_Deg_AtRecord_sfac_cast
import Theorems.hex_7a.hex_e5.Thm_GlobalTheory_Core_Deg_AtRecord_vand_pos
import Theorems.hex_3d.hex_df.Thm_GlobalTheory_Core_Deg_AtRecord_isHCParam_uS
import Theorems.hex_a5.hex_1f.Thm_GlobalTheory_Core_Deg_AtRecord_tcrit_eq
import Theorems.hex_d1.hex_af.Thm_GlobalTheory_Core_Deg_AtRecord_gaG_eq
import Theorems.hex_44.hex_84.Thm_GlobalTheory_Core_Deg_AtRecord_idxRows_eq
import Theorems.hex_23.hex_dc.Thm_CCRuleCW_main
import Theorems.hex_76.hex_ae.Thm_Formalism_BranchingDeterminantCap_OrthogonalSumAlt_main
import Theorems.hex_36.hex_78.Thm_Formalism_DivisionValues_ReductionFirst_main
import Theorems.hex_fe.hex_62.Thm_Formalism_FourierDecayAlt_Final_sz_eaSize
import Theorems.hex_79.hex_19.Thm_Formalism_FourierDecayAlt_Final_sz_propA
import Theorems.hex_3b.hex_42.Thm_Formalism_FourierDecayAlt_P_A6x7_Hess_main
import Theorems.hex_1c.hex_2f.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_main
import Theorems.hex_08.hex_11.Thm_Formalism_FourierDecayAlt_P_A6x7_Osc_main
import Theorems.hex_0c.hex_46.Thm_Formalism_FourierDecayAlt_P_A6x7_admitted_main
import Theorems.hex_1c.hex_03.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_main
import Theorems.hex_1d.hex_02.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_Crit_main
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_b2.hex_f2.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hpow
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_56.hex_23.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mem
import Theorems.hex_06.hex_4c.Thm_Formalism_FourierDecayAlt_P_PBJ_Asm_main
import Theorems.hex_3c.hex_70.Thm_Formalism_FourierDecayAlt_P_ProductIntervalFrames_main
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_57.hex_63.Thm_Formalism_FourierDecayAlt_P_Qx4_Dec_mem
import Theorems.hex_cf.hex_44.Thm_Formalism_FourierDecayAlt_P_Sz4_vand_pos
import Theorems.hex_0c.hex_3a.Thm_Formalism_FourierDecayAlt_P_Sz9_vand_pos
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_9e.hex_1e.Thm_Formalism_FourierDecayAlt_Q_Adapted_main
import Theorems.hex_b1.hex_bf.Thm_Formalism_FourierDecayAlt_Q_RttLevelZero_main
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_36.hex_1c.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_main
import Theorems.hex_25.hex_f1.Thm_Formalism_HermitianLattices_Ext_L3_BallB_IsStep_change
import Theorems.hex_e7.hex_77.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_mem
import Theorems.hex_37.hex_ff.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_mem
import Theorems.hex_7a.hex_0d.Thm_Formalism_L2_SG_Pf_FinLeviPf_SA_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_31.hex_e6.Thm_Formalism_MainNotions_BridgeLemma_gaG_eq
import Theorems.hex_b8.hex_30.Thm_Formalism_MainNotions_BridgeLemma_idxRows_eq
import Theorems.hex_dc.hex_31.Thm_Formalism_MainNotions_BridgeLemma_m_eq
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_cb.hex_5d.Thm_Formalism_MainNotions_Lnk_card_Tau
import Theorems.hex_9e.hex_f9.Thm_Formalism_MainNotions_StandardLattice_lVal_pos
import Theorems.hex_7e.hex_ab.Thm_Formalism_MainNotions_StandardLattice_massIdentity_holds
import Theorems.hex_2d.hex_d7.Thm_Formalism_MainNotions_StandardLattice_mass_ratio_eq
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_7e.hex_48.Thm_GlobalTheory_CharacterSumInverse_main
import Theorems.hex_68.hex_df.Thm_GlobalTheory_CritLevel_gaG_eq
import Theorems.hex_80.hex_68.Thm_GlobalTheory_CritLevel_idxRows_eq
import Theorems.hex_15.hex_d3.Thm_GlobalTheory_CritLevel_isHCParam_uS
import Theorems.hex_89.hex_ed.Thm_GlobalTheory_CritLevel_m_eq
import Theorems.hex_d4.hex_94.Thm_GlobalTheory_CritLevel_sfac_cast
import Theorems.hex_8a.hex_5b.Thm_GlobalTheory_CritLevel_tcrit_eq
import Theorems.hex_03.hex_34.Thm_GlobalTheory_CritLevel_vand_pos
import Theorems.hex_e4.hex_58.Thm_GlobalTheory_CubeTop_main
import Theorems.hex_06.hex_6d.Thm_GlobalTheory_FiniteFlatKilled_main
import Theorems.hex_b7.hex_b6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IsotypicSignedParameters_IsFdegPar_pos
import Theorems.hex_a0.hex_04.Thm_GlobalTheory_IntPair_Moves_symm
import Theorems.hex_2e.hex_e5.Thm_GlobalTheory_IntTerm_Transp_symm
import Theorems.hex_6d.hex_93.Thm_GlobalTheory_IntTerm_Transp_trans
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_ea.hex_5e.Thm_GlobalTheory_LatticeBoundedAction_main
import Theorems.hex_a9.hex_f1.Thm_GlobalTheory_LocalNormNegOne_main
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_1b.hex_4d.Thm_GlobalTheory_LoopC_GlueCount_main
import Theorems.hex_2f.hex_50.Thm_GlobalTheory_LoopC_RowGlue_main
import Theorems.hex_79.hex_99.Thm_GlobalTheory_LoopC_RowSplit_main
import Theorems.hex_27.hex_3d.Thm_GlobalTheory_LoopC_RowsGenus_main
import Theorems.hex_5d.hex_8b.Thm_GlobalTheory_MassOrth_main
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_Mass_CyclicDisc_main
import Theorems.hex_06.hex_6a.Thm_GlobalTheory_Mass_CyclicGenus_main
import Theorems.hex_dc.hex_61.Thm_GlobalTheory_Mass_DiscOrder_main
import Theorems.hex_43.hex_de.Thm_GlobalTheory_Mass_GenusOrb_main
import Theorems.hex_b5.hex_7c.Thm_GlobalTheory_Mass_Hyperplane_main
import Theorems.hex_05.hex_81.Thm_GlobalTheory_Mass_LocWitt_Rel_trans
import Theorems.hex_82.hex_f1.Thm_GlobalTheory_Mass_LocWitt_main
import Theorems.hex_b9.hex_4a.Thm_GlobalTheory_Mass_MaxExists_main
import Theorems.hex_ae.hex_c2.Thm_GlobalTheory_Mass_MaxFormula_main
import Theorems.hex_d5.hex_1a.Thm_GlobalTheory_Mass_MaxGenus_main
import Theorems.hex_4a.hex_47.Thm_GlobalTheory_Mass_OrbMono_main
import Theorems.hex_13.hex_38.Thm_GlobalTheory_Mass_RowEx_main
import Theorems.hex_8d.hex_c6.Thm_GlobalTheory_Mass_RowPerpMass_main
import Theorems.hex_8e.hex_ea.Thm_GlobalTheory_Mass_RowPerp_main
import Theorems.hex_8c.hex_1d.Thm_GlobalTheory_Mass_RowsRawMass_main
import Theorems.hex_9a.hex_e7.Thm_GlobalTheory_Mass_SplitOver_main
import Theorems.hex_a4.hex_3a.Thm_GlobalTheory_Mass_StdMass_main
import Theorems.hex_57.hex_b9.Thm_GlobalTheory_MaxLatDet_main
import Theorems.hex_c1.hex_1b.Thm_GlobalTheory_MaxLatExpo_main
import Theorems.hex_a4.hex_db.Thm_GlobalTheory_MaxLatStruct_main
import Theorems.hex_4e.hex_f1.Thm_GlobalTheory_Mem_Pre_T_prime
import Theorems.hex_2d.hex_95.Thm_GlobalTheory_Mem_card_Tau
import Theorems.hex_57.hex_17.Thm_GlobalTheory_NatMulMemUnitaryExistence_main
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_e1.hex_65.Thm_GlobalTheory_SublatCount_main
import Theorems.hex_df.hex_ed.Thm_GlobalTheory_UpperUnipotentMul_main
import Theorems.hex_26.hex_53.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_symm_8d5f0ee26747
import Theorems.hex_39.hex_c4.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_trans_9a77edd08c59
import Theorems.hex_10.hex_13.Thm_PI_CMT_main
import Theorems.hex_41.hex_5e.Thm_PI_IntAdCpctOpenWork_main
import Theorems.hex_00.hex_f7.Thm_PI_LocGlobInclWork_main
import Theorems.hex_00.hex_86.Thm_PI_QmLemDWork_main
import Theorems.hex_01.hex_de.Thm_PI_QmSandwichWork_main
import Theorems.hex_19.hex_3e.Thm_PI_QnWCellW_main
import Theorems.hex_9e.hex_0e.Thm_PI_UnitaryCorollaryDerivatives_CRH_main
import Theorems.hex_8a.hex_6c.Thm_PI_UnitaryGroupMassFormula_AdIndexEq_QRG_main
import Theorems.hex_8e.hex_64.Thm_PI_WeylForKWork_DimensionInduction_main
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_c3.hex_b7.Thm_ReciprocityTheory_ChartRestriction_DS_vand_pos
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_6e.hex_90.Thm_UpperTheory_Reformulated_B_ExistsCoprimeMulDvdPow_main
import Theorems.hex_cb.hex_30.Thm_UpperTheory_Reformulated_B_SelectionLemmas_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.PackageTie2 Formalism.L2.SG.TermTieOf GlobalTheory.Core.Deg
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open NumberField Finset
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Deg GlobalTheory.Core.Deg.AtRecord
open Formalism.FourierDecayAlt
namespace GlobalTheory.Core.Deg.AtRecord
theorem _root_.solution (D : D7) (hM : UnitaryVolumeMass.stMassRatio D) (hR : LocalBesselAndTopKernel.FamilyMidVolume D) (hv : 0 < D.host.v)
    (hg0 : 4 ≤ D.host.g 0) (hg1 : 4 ≤ D.host.g 1) : UnitaryVolumeMass.cTvA D := by
  intro u
  have hk := D.R.m_add_three_le_k
  have hm2 := D.R.two_le_m
  have hm := m_eq D.R
  have hst := GlobalTheory.Mass.StdMass.main D.host.E D.sp.cm.cmUnram
  set S := sizeData D u with hS
  have hf : S.f = D.R.f := D.what₂.card_Tau
  have hSm : S.m = D.R.m := hm.symm
  have hn : S.n = D.R.r := by
    show D.R.k + S.m - 1 = D.R.r
    rw [hSm]; rfl
  have hVu : ∀ τ, 0 < vand (uS D u τ) := fun τ => vand_pos (isHCParam_uS D u τ).1
  have hOk : S.Ok := ⟨show 1 ≤ D.R.k by omega, hv, by rw [hf]; rfl, (D.host.g_prime 0).two_le,
    (D.host.g_prime 1).two_le, (D.mem u).A.T_prime.two_le, (hst D.R.k).2.2.1, hVu⟩
  have hMR : S.MassRatios := by
    intro M h1 _
    have h1' : D.R.k < M := h1
    have h := hM M (by omega) _ _ _ _ _ _ (hst M).1 (hst (M - 1)).1 (hst M).2.1 (hst (M - 1)).2.1
    rw [StandardLattice.mass_ratio_eq] at h
    replace h := (div_eq_iff (hst (M - 1)).2.2.1.ne').1 h
    rw [hf]
    refine h.trans ?_
    unfold StandardLattice.ratioH
    rw [Real.rpow_neg (hOk.hdF ▸ by positivity), ← Real.sqrt_eq_rpow, div_eq_mul_inv]
    rfl
  have hLB : S.LBound := by
    intro M h1 _
    have h1' : D.R.k < M := h1
    rw [hf]
    exact ⟨StandardLattice.lVal_pos D M (by omega), StandardLattice.massIdentity_holds D M (by omega)⟩
  have hCC : S.ColumnCount := by
    have h := (hR _ _ _ (hst D.R.k).1).1 (hst D.R.k).2.1 u
    rw [gaG_eq, ← sfac_cast] at h
    unfold Sz.SizeData.ColumnCount Sz.SizeData.idxCol
    rw [hf]
    exact h
  have hD : S.Dstar = D.what₂.Dstar := by
    have h := (hR _ _ _ (hst D.R.r).1).2 (hst D.R.r).2.1
    rw [idxRows_eq] at h
    unfold Sz.SizeData.Dstar Sz.SizeData.idxRow
    rw [hf, hn]
    exact h.symm
  have hA := Final.sz_propA _ S hOk hMR hCC
  obtain ⟨hE0, hE⟩ := Final.sz_eaSize _ S hOk hLB (show 2 ≤ D.R.k by omega) hg0 hg1
  have hpow : ∀ τ, 0 < S.TcritPow τ ∧ (Tcrit D u τ / Tr D u) ^ D.R.k = S.TcritPow τ / (S.T : ℝ) ^ S.k := by
    intro τ
    have hrd : S.rd = D.host.rdE := by
      show 2 * (D.host.rdE / 2) = _
      ring
    have hVV : S.VV τ = VV D τ := by
      unfold Sz.SizeData.VV VV
      rw [hn, sfac_cast]; rfl
    have hpos : 0 < S.TcritPow τ := by
      have h1 : 0 < S.ka := div_pos Real.pi_pos hv
      have h2 : 0 < S.rd := mul_pos two_pos hv
      have h3 : 0 < S.g := by
        have a : (0 : ℝ) < D.host.g 0 := by exact_mod_cast (D.host.g_prime 0).pos
        have b : (0 : ℝ) < D.host.g 1 := by exact_mod_cast (D.host.g_prime 1).pos
        exact mul_pos a b
      have h4 : 0 < S.VV τ := by
        rw [hVV]; exact mul_pos (D.dsig_pos τ) (prod_pos fun i _ => by positivity)
      have h5 : 0 < S.Vu τ := hVu τ
      unfold Sz.SizeData.TcritPow Sz.TcritPow
      positivity
    refine ⟨hpos, ?_⟩
    have e : Tcrit D u τ = S.TcritPow τ ^ ((1 : ℝ) / (D.R.k : ℝ)) := by
      rw [tcrit_eq D hv]
      unfold Sz.SizeData.TcritPow Sz.Tcrit
      rw [hrd, hVV, hSm]; rfl
    rw [div_pow, e, one_div, Real.rpow_inv_natCast_pow hpos.le (by omega)]
    rfl
  have hP : 0 ≤ ∏ τ, S.TcritPow τ / (S.T : ℝ) ^ S.k :=
    prod_nonneg fun τ _ => div_nonneg (hpow τ).1.le (by positivity)
  have e2 : (2 : ℝ) ^ ((3 : ℝ) - D.R.k) = 8 / 2 ^ S.k := by
    rw [Real.rpow_sub two_pos, Real.rpow_natCast]; norm_num; rfl
  rw [prod_congr rfl fun τ _ => (hpow τ).2, e2, ← hD, ← hf]
  change _ ≤ S.Dstar / S.du ∧ S.Dstar / S.du ≤ _
  rw [hA]
  rw [abs_le] at hE
  refine ⟨mul_le_mul_of_nonneg_right ?_ hP, mul_le_mul_of_nonneg_right ?_ hP⟩
  · exact (Real.le_log_iff_exp_le hE0).1 hE.1
  · exact (Real.log_le_iff_le_exp hE0).1 hE.2
end GlobalTheory.Core.Deg.AtRecord
