-- Prove2me | solution 1 for GlobalTheory.RowsBClosing.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T08:41:52.952408+00:00
-- url     : https://prove2.me/submissions/3c9e0511-676f-4b31-83f7-6f3acbad4948

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_aa.hex_46.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GoodIdempotentFixesOfOnlySeriesOfLabelActs
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitThetaCorrespondenceOfLocalPairings
import Definitions.hex_d8.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ImportsBisAlt
import Definitions.hex_18.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIrreducibleTwist
import Definitions.hex_b9.hex_14.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RowSizeOfUnitarySphericalComponent
import Definitions.hex_71.hex_31.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitBCOfGalIso
import Definitions.hex_24.hex_74.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaOneGenusOne
import Definitions.hex_dd.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitarySphericalComponentOfReading
import Definitions.hex_95.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_Adm4OfRowsAStatement
import Definitions.hex_5e.hex_80.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AwayRepIsoLoc
import Definitions.hex_25.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PairReadingOfJoinStatement
import Definitions.hex_fc.hex_04.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsTrueReadingWithLawsStatement
import Definitions.hex_cf.hex_41.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalRepOfReadingLawsStatement
import Definitions.hex_82.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSplitPlaceEq
import Definitions.hex_94.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TypeOrthogonalityOfFormStatement
import Definitions.hex_62.hex_90.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RowsBAndLocalLifts
import Theorems.hex_9f.hex_0b.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_main
import Theorems.hex_6c.hex_75.Thm_CrisExtension_Bridge_CrisLoc_CrisExtensionLemmas_main
import Theorems.hex_76.hex_ae.Thm_Formalism_BranchingDeterminantCap_OrthogonalSumAlt_main
import Theorems.hex_36.hex_78.Thm_Formalism_DivisionValues_ReductionFirst_main
import Theorems.hex_36.hex_1c.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_main
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_3c.hex_32.Thm_Formalism_NormUnitaryCountingLemmas_NU_rep
import Theorems.hex_a5.hex_03.Thm_GlobalTheory_AbelianSumIdentityFirst_main
import Theorems.hex_b3.hex_0e.Thm_GlobalTheory_AdmIface_main
import Theorems.hex_62.hex_d7.Thm_GlobalTheory_ArtinSchreierWitt_main
import Theorems.hex_c1.hex_00.Thm_GlobalTheory_BCGal_main
import Theorems.hex_8d.hex_fe.Thm_GlobalTheory_BlockSplitProd_main
import Theorems.hex_23.hex_f4.Thm_GlobalTheory_BlockSplitProof_main
import Theorems.hex_1c.hex_a1.Thm_GlobalTheory_BlockSupp_main
import Theorems.hex_45.hex_5d.Thm_GlobalTheory_ClosedSubgroupCriterion_main
import Theorems.hex_57.hex_22.Thm_GlobalTheory_CuspSupportExist_main
import Theorems.hex_11.hex_1a.Thm_GlobalTheory_DiscEval_main
import Theorems.hex_6a.hex_31.Thm_GlobalTheory_DoubleCosetIndicatorSum_main
import Theorems.hex_a7.hex_4f.Thm_GlobalTheory_ExactIrr_main
import Theorems.hex_20.hex_19.Thm_GlobalTheory_FinTypSpanLoc_main
import Theorems.hex_dd.hex_3e.Thm_GlobalTheory_GLq_HcRing_main
import Theorems.hex_99.hex_cc.Thm_GlobalTheory_GLq_Leibniz_main
import Theorems.hex_bf.hex_20.Thm_GlobalTheory_GLq_ResCuspProd_main
import Theorems.hex_34.hex_20.Thm_GlobalTheory_GlobDet_main
import Theorems.hex_b5.hex_1c.Thm_GlobalTheory_HCComm_main
import Theorems.hex_a5.hex_96.Thm_GlobalTheory_HeckeComp_main
import Theorems.hex_b5.hex_e1.Thm_GlobalTheory_HeckeIso_main
import Theorems.hex_51.hex_d1.Thm_GlobalTheory_InertLocUnitary_main
import Theorems.hex_d8.hex_27.Thm_GlobalTheory_InertialTypes_main
import Theorems.hex_43.hex_2e.Thm_GlobalTheory_IntegerShiftSingle_main
import Theorems.hex_02.hex_8f.Thm_GlobalTheory_IntegralMultiples_main
import Theorems.hex_ff.hex_f6.Thm_GlobalTheory_IsolatedTheoremThree_main
import Theorems.hex_a7.hex_06.Thm_GlobalTheory_IterationConvergence_main
import Theorems.hex_c9.hex_d1.Thm_GlobalTheory_LabelNorm_main
import Theorems.hex_ea.hex_5e.Thm_GlobalTheory_LatticeBoundedAction_main
import Theorems.hex_af.hex_c8.Thm_GlobalTheory_LocCompSplit_main
import Theorems.hex_d9.hex_65.Thm_GlobalTheory_LocSplitGraph_main
import Theorems.hex_16.hex_b3.Thm_GlobalTheory_LocVec_main
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_cf.hex_f9.Thm_GlobalTheory_LocalNormBound_main
import Theorems.hex_a9.hex_f1.Thm_GlobalTheory_LocalNormNegOne_main
import Theorems.hex_18.hex_aa.Thm_GlobalTheory_MatrixEntryBound_main
import Theorems.hex_03.hex_2c.Thm_GlobalTheory_MemLoc_SecUniq_main
import Theorems.hex_5f.hex_fd.Thm_GlobalTheory_MiscellaneousLemmas_main
import Theorems.hex_7a.hex_41.Thm_GlobalTheory_MuTameQS_main
import Theorems.hex_74.hex_ea.Thm_GlobalTheory_NRows_Inputs_adm1
import Theorems.hex_57.hex_17.Thm_GlobalTheory_NatMulMemUnitaryExistence_main
import Theorems.hex_e3.hex_c1.Thm_GlobalTheory_NatMulMem_main
import Theorems.hex_bf.hex_3d.Thm_GlobalTheory_NormPowSubOne_main
import Theorems.hex_dc.hex_b0.Thm_GlobalTheory_OrbitGrowth_main
import Theorems.hex_b7.hex_88.Thm_GlobalTheory_PadicComplexHost_main
import Theorems.hex_4f.hex_d7.Thm_GlobalTheory_PolynomialCoeffEq_main
import Theorems.hex_23.hex_0a.Thm_GlobalTheory_PolynomialNormBound_main
import Theorems.hex_6e.hex_fc.Thm_GlobalTheory_PowerTwoNormLowerBound_main
import Theorems.hex_c3.hex_b5.Thm_GlobalTheory_ProductLeftMaps_main
import Theorems.hex_f1.hex_b5.Thm_GlobalTheory_ProofStatement_main
import Theorems.hex_fc.hex_26.Thm_GlobalTheory_Proof_ThetaOneGenusOne_thetaOne_of_ties
import Theorems.hex_db.hex_eb.Thm_GlobalTheory_Pst_NoLogTheta_main
import Theorems.hex_a7.hex_1e.Thm_GlobalTheory_RepOfLocal_main
import Theorems.hex_8a.hex_d7.Thm_GlobalTheory_RootsOfUnityInjectiveInertiaEigenvalues_main
import Theorems.hex_58.hex_94.Thm_GlobalTheory_RowLaws_main
import Theorems.hex_58.hex_40.Thm_GlobalTheory_RowSizeClosing_rowSize_of_unitarySphericalComponent
import Theorems.hex_68.hex_c3.Thm_GlobalTheory_RowTie_splitBC_of_galIso
import Theorems.hex_c2.hex_37.Thm_GlobalTheory_RowTie_split_theta_correspondence_of_local_pairings
import Theorems.hex_d4.hex_02.Thm_GlobalTheory_RowUnitProof_rowUnit_of_isTrue
import Theorems.hex_aa.hex_59.Thm_GlobalTheory_SatakeBound_main
import Theorems.hex_16.hex_26.Thm_GlobalTheory_SatakeExists_main
import Theorems.hex_02.hex_bb.Thm_GlobalTheory_SimilarTranspose_main
import Theorems.hex_24.hex_34.Thm_GlobalTheory_SmoothForms_SecondKind_main
import Theorems.hex_0f.hex_06.Thm_GlobalTheory_SpanLoc_main
import Theorems.hex_6d.hex_df.Thm_GlobalTheory_SpanQuotientTensor_main
import Theorems.hex_3d.hex_ff.Thm_GlobalTheory_SplitAdelic_main
import Theorems.hex_b7.hex_5f.Thm_GlobalTheory_SplitPairLift_main
import Theorems.hex_c1.hex_96.Thm_GlobalTheory_SplitRead_unitarySphericalComponent_of_reading
import Theorems.hex_62.hex_cc.Thm_GlobalTheory_SublatticeFacts_main
import Theorems.hex_60.hex_f8.Thm_GlobalTheory_SuppStage_main
import Theorems.hex_52.hex_2a.Thm_GlobalTheory_T_adm4_of_rows_a
import Theorems.hex_e9.hex_62.Thm_GlobalTheory_T_exists_true_reading_with_laws
import Theorems.hex_f9.hex_ac.Thm_GlobalTheory_T_local_rep_of_reading_laws
import Theorems.hex_b9.hex_4a.Thm_GlobalTheory_T_pair_reading_of_join
import Theorems.hex_5b.hex_e2.Thm_GlobalTheory_T_type_orthogonality_of_form
import Theorems.hex_b4.hex_94.Thm_GlobalTheory_ThetaLiftGL_main
import Theorems.hex_31.hex_65.Thm_GlobalTheory_TorusEigenform_main
import Theorems.hex_b7.hex_20.Thm_GlobalTheory_TypeBlockConj_main
import Theorems.hex_78.hex_fc.Thm_GlobalTheory_TypeBlockPf_main
import Theorems.hex_36.hex_8a.Thm_GlobalTheory_TypesAtPin_main
import Theorems.hex_b1.hex_96.Thm_GlobalTheory_UnRep_StdInhab_main
import Theorems.hex_e7.hex_cf.Thm_GlobalTheory_UnimodularLatticeLemma_main
import Theorems.hex_df.hex_ed.Thm_GlobalTheory_UpperUnipotentMul_main
import Theorems.hex_f0.hex_c7.Thm_GlobalTheory_VectorInclusion_main
import Theorems.hex_50.hex_8c.Thm_MulPowEq_Bridge_CrisLoc_MulPowEqLemmas_main
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_55.hex_a3.Thm_P2M_GlobalTheory_ExistsNatMulIsIntegral__main_38cfb947c5e1
import Theorems.hex_4a.hex_7d.Thm_PI_HJP_main
import Theorems.hex_41.hex_5e.Thm_PI_IntAdCpctOpenWork_main
import Theorems.hex_8a.hex_6c.Thm_PI_UnitaryGroupMassFormula_AdIndexEq_QRG_main
import Theorems.hex_42.hex_9a.Thm_PI_UnitaryGroupMassFormula_HassePresH_main
import Theorems.hex_67.hex_26.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_main
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu
import Theorems.hex_cb.hex_30.Thm_UpperTheory_Reformulated_B_SelectionLemmas_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.RowsBClosing
namespace GlobalTheory.RowsBClosing
theorem _root_.solution : GlobalTheory.NRows.Hypotheses₂ → ∀ (hL : GlobalTheory.Published.LocalLanglandsGL) (D : D7) (P : Pin hL D), Join P →
    GlobalTheory.NRows.RowsA D → Formalism.MainNotions.SumRepresentations.adm1 D → (∀ i : D.nd.Loc, GlobalTheory.RowCopy.LamPos D (D.nd.mu i) (D.nd.j i)) →
    GlobalTheory.NRows.RowsB D ∧ ∀ i, PairLift D.nd D.naut i ∧ SplitBC D.nd D.naut i ∧ RepOfLoc D.nd D.naut i := by
  intro hPr hL D P J hA h1 hpos
  have hRM : ∀ i : D.nd.Loc, Nonempty (RowMod D P.rep (D.nd.j i)) := fun i => ⟨J.rowM i⟩
  obtain ⟨S, hT, hLaws, -⟩ := GlobalTheory.T.exists_true_reading_with_laws hPr.fin hL D P hRM
  have hU : RowUnit S := GlobalTheory.RowUnitProof.rowUnit_of_isTrue hL D P hRM S hT
  have hPR : PairRead S := GlobalTheory.T.pair_reading_of_join hPr.bz hL D P J S hT hU
  have hpair : ∀ i, PairLift D.nd D.naut i :=
    GlobalTheory.SplitPairLift.main hPr.bz hPr.bern hPr.howe _ _ _ D.nd D.naut P.T S hLaws hU hPR
  have hIf := GlobalTheory.AdmIface.main D
  have hcheb : ChebSplit D.nd := (hIf.2.1 hA.a5).1
  have hsplit : ∀ i, SplitBC D.nd D.naut i := fun i =>
    GlobalTheory.RowTie.splitBC_of_galIso _ _ _ D.nd D.naut i (GlobalTheory.BCGal.main D hA.tie0 hA.a2 hA.temp i) hcheb hA.an2
  have hrep : ∀ i, RepOfLoc D.nd D.naut i := GlobalTheory.T.local_rep_of_reading_laws hL D P S hT hLaws
  have hbc : ∀ i, BCEx D.nd D.naut i := hIf.1 h1
  have horth : ∀ i, GlobalTheory.ThetaExh.TypeOrth D.nd D.naut i := fun i => GlobalTheory.T.type_orthogonality_of_form hL D P i (J.form i)
  refine ⟨⟨?_, GlobalTheory.RowTie.split_theta_correspondence_of_local_pairings D hpair, GlobalTheory.T.adm4_of_rows_a hPr hL D P hRM hA,
    GlobalTheory.Proof.ThetaOneGenusOne.thetaOne_of_ties D hpos hpair horth hbc hsplit hrep⟩, fun i => ⟨hpair i, hsplit i, hrep i⟩⟩
  exact GlobalTheory.RowSizeClosing.rowSize_of_unitarySphericalComponent D
    (GlobalTheory.SplitRead.unitarySphericalComponent_of_reading hPr.bz _ _ _ D.nd D.naut P.T S hLaws hU)
end GlobalTheory.RowsBClosing
