-- Prove2me | solution 1 for GlobalTheory.Fc.AllAtMemberStage0.allRows_of_open0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T09:01:01.301962+00:00
-- url     : https://prove2.me/submissions/bfbb534d-3960-4573-80bd-a317602533b8

import Mathlib
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
import Definitions.hex_fc.hex_42.Def_Formalism_UnipotentAdelicQuotients_SiegelWeilUnitaryConvergent
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_08.hex_88.Def_Formalism_SharpRestriction_GlobalSchurBounds_MassRatioUnfoldedOfTheoremTwo
import Definitions.hex_94.hex_44.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_GeometricWeakTiesOfStrong
import Definitions.hex_a8.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeServiceGlobalReciprocityStatement
import Definitions.hex_ff.hex_16.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RowAAtGAtBuilt
import Definitions.hex_96.hex_33.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DivisionSecondComplementConstructedPoints
import Definitions.hex_82.hex_72.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RowJOnOfRowHPA
import Definitions.hex_e6.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PeriodEntriesAtBuiltStatement
import Definitions.hex_5e.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ClassCountBoundParamsLambdaConstructedPoints
import Definitions.hex_fc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RowHInstROfHU
import Definitions.hex_04.hex_71.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LPrjSurjAt
import Definitions.hex_f0.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TupAllUsedAtPart
import Definitions.hex_de.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryHyperplaneVolumeRatioSiegelWeil
import Definitions.hex_1d.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AtChoice
import Definitions.hex_fd.hex_25.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowCountsOfLabels
import Definitions.hex_47.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowHTwOfTie
import Definitions.hex_da.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowRepresentationBasePosition
import Definitions.hex_d6.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LinkedBundlesOfCasselmanWallach
import Theorems.hex_88.hex_b9.Thm_GlobalTheory_Fc_AllAtMemberStage0_eventually_coreProperty_of_forall
import Theorems.hex_59.hex_52.Thm_GlobalTheory_Fc_AllAtMemberStage0_eventually_coreProperty_mono
import Theorems.hex_e8.hex_72.Thm_GlobalTheory_Fc_AllAtMemberStage0_forall_linked_bundles_and
import Theorems.hex_d1.hex_a3.Thm_GlobalTheory_Fc_AllAtMemberStage0_linkR_of_isLinked
import Theorems.hex_99.hex_05.Thm_Formalism_BasicNotions_D7_NuFull_good
import Theorems.hex_23.hex_42.Thm_Formalism_BasicNotions_D7_RRFull_good
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_4c.hex_36.Thm_Formalism_FourierDecayAlt_P5_TwistedTransfer_WaveHyp_kap
import Theorems.hex_32.hex_75.Thm_Formalism_FourierDecayAlt_P_CutMP_TVCrdLoc_loc
import Theorems.hex_d6.hex_43.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_good
import Theorems.hex_79.hex_62.Thm_Formalism_FourierDecayAlt_P_RecText_geo
import Theorems.hex_6c.hex_18.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_OD_good
import Theorems.hex_9f.hex_89.Thm_Formalism_FourierDecayAlt_P_Ux11_loc
import Theorems.hex_1b.hex_17.Thm_Formalism_L2_Col_GFamS_PosH_good
import Theorems.hex_8c.hex_d7.Thm_Formalism_L2_Col_GFam_PosH_good
import Theorems.hex_ee.hex_55.Thm_Formalism_L2_Col_GSD_PosH_good
import Theorems.hex_9d.hex_ee.Thm_Formalism_L2_DIV_IsBaseChar_good
import Theorems.hex_f5.hex_d9.Thm_Formalism_L2_DIV_Tup_good
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_54.hex_a6.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_good
import Theorems.hex_2e.hex_e2.Thm_Formalism_L2_SG_RealObj_InfCut_PtRepPf_Fr_p1
import Theorems.hex_23.hex_6b.Thm_Formalism_L2_SG_RealObj_InfCut_PtRepPf_Fr_p2
import Theorems.hex_04.hex_e6.Thm_Formalism_L2_SG_RealObj_InfCut_PtRepPf_Fr_p3
import Theorems.hex_57.hex_24.Thm_Formalism_L2_SG_RealObj_InfCut_PtRepPf_Fr_p4
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_be.hex_bc.Thm_Formalism_MainNotions_ColumnSystems_Pf_SegHyp_geo
import Theorems.hex_98.hex_a7.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_p1
import Theorems.hex_2b.hex_2d.Thm_Formalism_MainNotions_DIV_Ev_imp
import Theorems.hex_0c.hex_45.Thm_Formalism_MainNotions_G_ExtremalProjector_R1
import Theorems.hex_a6.hex_15.Thm_Formalism_MainNotions_LatticeVariant_Pack_good
import Theorems.hex_bd.hex_93.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hA
import Theorems.hex_be.hex_76.Thm_Formalism_MainNotions_OrbitPlaces_KG_loc
import Theorems.hex_5e.hex_7b.Thm_GlobalTheory_ActValues_good
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_61.hex_fa.Thm_GlobalTheory_CountRowByName_row_counts_of_labels
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_c8.hex_f4.Thm_GlobalTheory_EX_DC_HostExQW_imp
import Theorems.hex_96.hex_b4.Thm_GlobalTheory_EX_DC_HostWW_imp
import Theorems.hex_88.hex_aa.Thm_GlobalTheory_EX_DC_ObjC_imp
import Theorems.hex_69.hex_e8.Thm_GlobalTheory_EX_HostExP_imp
import Theorems.hex_89.hex_29.Thm_GlobalTheory_EX_HostExW_imp
import Theorems.hex_f4.hex_52.Thm_GlobalTheory_EX_KitExW_imp
import Theorems.hex_fa.hex_81.Thm_GlobalTheory_EX_KitEx_imp
import Theorems.hex_4e.hex_02.Thm_GlobalTheory_EX_OB_RecEx_imp
import Theorems.hex_f4.hex_51.Thm_GlobalTheory_EX_SzRow_imp
import Theorems.hex_2c.hex_75.Thm_GlobalTheory_Ex_FamVal_good
import Theorems.hex_d6.hex_47.Thm_GlobalTheory_Ex_GtValues_good
import Theorems.hex_ae.hex_ce.Thm_GlobalTheory_Ex_ThetaSeries_good
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_Fc_ClassTwoEntries_divisionSecondComplement_constructedPoints
import Theorems.hex_6b.hex_2d.Thm_GlobalTheory_Fc_JOnBundle_row_jOn_of_row_hPA
import Theorems.hex_6d.hex_d8.Thm_GlobalTheory_Fc_R0_classCountBound_paramsLambda_constructedPoints
import Theorems.hex_65.hex_8d.Thm_GlobalTheory_Fc_R1_ZLAt_row_zL
import Theorems.hex_05.hex_f8.Thm_GlobalTheory_Fc_R1_row_hRB_univ
import Theorems.hex_0a.hex_58.Thm_GlobalTheory_Fc_RL_At_of_row
import Theorems.hex_73.hex_75.Thm_GlobalTheory_Fc_RowE_imp
import Theorems.hex_77.hex_e2.Thm_GlobalTheory_Fc_Row_imp
import Theorems.hex_fd.hex_dc.Thm_GlobalTheory_Fc_StageZeroRow_row_rRows_stage0
import Theorems.hex_3a.hex_b7.Thm_GlobalTheory_Fc_row_aAtG_at_built
import Theorems.hex_e9.hex_50.Thm_GlobalTheory_Fc_row_hTw_of_tie
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_85.hex_08.Thm_GlobalTheory_IsoValConst_good
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_af.hex_4d.Thm_GlobalTheory_LocalRows_rows_lg
import Theorems.hex_1b.hex_7b.Thm_GlobalTheory_Mem_Top_EvG_imp
import Theorems.hex_6e.hex_4e.Thm_GlobalTheory_Mem_Top_LgOn_imp
import Theorems.hex_72.hex_ce.Thm_GlobalTheory_Mem_Top_RecAtG_imp
import Theorems.hex_26.hex_4d.Thm_GlobalTheory_NRows_LamUsed_loc
import Theorems.hex_3c.hex_6b.Thm_GlobalTheory_ObjExCompare_Common_imp
import Theorems.hex_61.hex_a1.Thm_GlobalTheory_RealWeil_Sm_good
import Theorems.hex_f0.hex_f4.Thm_GlobalTheory_SW_DblPer_of_row
import Theorems.hex_cb.hex_55.Thm_GlobalTheory_ShFam_FinalTheorems_geo
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_7a.hex_d3.Thm_GlobalTheory_TUniq_MapBy_lab
import Theorems.hex_da.hex_44.Thm_GlobalTheory_T_hecke_service_global_reciprocity
import Theorems.hex_95.hex_27.Thm_GlobalTheory_T_period_entries_at_built
import Theorems.hex_2a.hex_f1.Thm_GlobalTheory_ThetaInValues_good
import Theorems.hex_73.hex_9d.Thm_GlobalTheory_TwistChoice_SameExport_good
import Theorems.hex_0f.hex_af.Thm_GlobalTheory_ValuesPullIso_good
import Theorems.hex_ea.hex_24.Thm_GlobalTheory_VolRatioFromSecondClause_volumeRatio
import Theorems.hex_8f.hex_c9.Thm_GlobalTheory_VolRatioFromSiegelWeil_volumeRatio
import Theorems.hex_fc.hex_0c.Thm_GlobalTheory_ZM_NearBuild_Den_loc
import Theorems.hex_b4.hex_cc.Thm_GlobalTheory_row_hInstR_of_hU
import Theorems.hex_9b.hex_4a.Thm_P2M_GlobalTheory_Mem_Top_large__imp_d2106af18c96
import Theorems.hex_7f.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tie
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_42.hex_3b.Thm_UpperTheory_Reformulated_B_Qe25_loc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.RT GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Fc
open GlobalTheory GlobalTheory.Fc GlobalTheory.Fc.AllAtMemberStage0
namespace GlobalTheory.Fc.AllAtMemberStage0
theorem _root_.solution : GlobalTheory.Published.GlobalArtinReciprocity → HeckeCharacterZeroLocus.SiegelWeilU.SiegelWeilUnitaryConvergent → GlobalTheory.Published.DiscreteSeriesCover → GlobalTheory.Published.HarishChandraModules → GlobalTheory.Published.CuspRapidDecay → GlobalTheory.Published.CasselmanWallach → GlobalTheory.Published.DiscreteSeriesClassification → GlobalTheory.BigOn.OntoX → GlobalTheory.BigTop.LamLow → ∀ (hL : GlobalTheory.Published.LocalLanglandsGL) (N : NExt hL) (S : SExt) (Γ : GeoP) (NN : FamClass → Prop), S0.Open0 (prmR N S Γ) → RL.At (prmR N S Γ) S0.CovolumeBound' → RL.At (prmR N S Γ) S0.FunctorialityCondition → RL.At (prmR N S Γ) (fun Q L => R1.PredicateAtBundlePoints Q L NN) → AllRows KPx (IsBuiltE (prmR N S Γ).s) (IsGoodE (prmR N S Γ).s) (IsLinked (prmR N S Γ)) NN DRS := by
  intro hA hSW p1 p2 p3 p4 p5 h3 h4 hL N S Γ NN o hl3 hfun hN
  have six := GlobalTheory.T.period_entries_at_built (prmR N S Γ).s (IsLinked (prmR N S Γ))
  have hU := GlobalTheory.VolRatioFromSiegelWeil.volumeRatio hSW
  have loc := GlobalTheory.LocalRows.rows_lg hSW KPx (IsBuiltE (prmR N S Γ).s) (IsGoodE (prmR N S Γ).s) (IsLinked (prmR N S Γ))
  exact
    { hn4 := eventually_coreProperty_of_forall fun Q => (R0.classCountBound_paramsLambda_constructedPoints _ Q _).1
      jOn := eventually_coreProperty_mono o.hPA fun Q h => JOnBundle.row_jOn_of_row_hPA Q _ h
      hInstR := eventually_coreProperty_of_forall fun Q => GlobalTheory.row_hInstR_of_hU hU _ Q _
      aC2 := eventually_coreProperty_of_forall fun Q => ClassTwoEntries.divisionSecondComplement_constructedPoints _ Q _
      aP10 := six.2.2.2.2.2
      aAtG := row_aAtG_at_built _ rfl _
      aPt0 := six.1
      aPtTw := six.2.1
      aPer0 := six.2.2.1
      aPerTw := six.2.2.2.1
      tie := six.2.2.2.2.1
      hRB := eventually_coreProperty_of_forall fun Q => R1.row_hRB_univ p1 p2 p3 p4 Q _
      hTw := eventually_coreProperty_mono o.tie fun Q h => row_hTw_of_tie Q _ h
      hPA := o.hPA
      hLamP := o.hLamP
      hDivG := o.hDivG
      hDcPtG := o.hDcPtG
      selJ := o.selJ
      sLp := loc.1
      sO := loc.2.1
      hServ := RL.At.of_row (GlobalTheory.T.hecke_service_global_reciprocity hA (prmR N S Γ) _ (linkR_of_isLinked _))
      zL := eventually_coreProperty_mono o.hPA fun Q h => R1.ZLAt.row_zL Q _ h
      hTF := loc.2.2
      c30 := GlobalTheory.CountRowByName.row_counts_of_labels hSW KPx _ _ _ o.lab
      rRows := eventually_coreProperty_mono (forall_linked_bundles_and (forall_linked_bundles_and (forall_linked_bundles_and o.hPA o.hDivG) (forall_linked_bundles_and o.good o.geo))
          (forall_linked_bundles_and (forall_linked_bundles_and hl3 hfun) (forall_linked_bundles_and (forall_linked_bundles_and o.mi o.kap) o.df)))
        fun Q h => StageZeroRow.row_rRows_stage0 p1 p2 p3 p4 p5 h3 h4 Q _
          (h.imp fun _ _ _ t => t.1.1.1) (h.imp fun _ _ _ t => t.1.1.2) (h.imp fun _ _ _ t => t.1.2.1)
          (h.imp fun _ _ _ t => t.1.2.2) (h.imp fun _ _ _ t => t.2.1.1) (h.imp fun _ _ _ t => t.2.1.2)
          (h.imp fun _ _ _ t => t.2.2.1.1) (h.imp fun _ _ _ t => t.2.2.1.2) (h.imp fun _ _ _ t => t.2.2.2)
      nRest := hN }
end GlobalTheory.Fc.AllAtMemberStage0
