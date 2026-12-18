-- Prove2me | solution 1 for GlobalTheory.HermitianSkewAdaptation.isSum_of_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T04:33:52.74236+00:00
-- url     : https://prove2.me/submissions/8b58086f-4a24-43f6-a725-9970176c1f43

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_62.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RatInOfUnit
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_82.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegIdxOfIsStd
import Definitions.hex_f7.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseFits
import Definitions.hex_3d.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaneSplit
import Definitions.hex_e5.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StageTriangleFactorStepFirst
import Definitions.hex_61.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHyperbolicPlaneSplitHermitianLatticeSpace
import Definitions.hex_13.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewHermitianSelfDualLatticeHyperbolicPlaneSplit
import Definitions.hex_af.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TowerStageSuccessorCoefficients
import Theorems.hex_85.hex_18.Thm_GlobalTheory_HermitianSkewAdaptation_crd_add
import Theorems.hex_bb.hex_c5.Thm_GlobalTheory_HermitianSkewAdaptation_crd_smul
import Theorems.hex_52.hex_d1.Thm_GlobalTheory_HermitianSkewAdaptation_crd_surj
import Theorems.hex_d1.hex_d1.Thm_GlobalTheory_HermitianSkewAdaptation_crd_inj
import Theorems.hex_01.hex_6b.Thm_GlobalTheory_HermitianSkewAdaptation_crd_map
import Theorems.hex_7d.hex_31.Thm_GlobalTheory_HermitianSkewAdaptation_hD_swap
import Theorems.hex_5c.hex_e8.Thm_GlobalTheory_HermitianSkewAdaptation_isomEmb_inj
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_b0.hex_e5.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_form_smul_left
import Theorems.hex_23.hex_ac.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_form_smul_right
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_1b.hex_73.Thm_Formalism_FourierDecayAlt_P_MAx1_form
import Theorems.hex_9f.hex_d7.Thm_Formalism_FourierDecayAlt_P_Mx2_form
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_38.hex_0c.Thm_Formalism_HC_Der_cm
import Theorems.hex_c6.hex_b5.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_form
import Theorems.hex_c9.hex_00.Thm_Formalism_HermitianLattices_Ext_L3_integralBasisSpans_form_single
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_74.hex_56.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_extendedWeightWeylDimension_star_star
import Theorems.hex_9a.hex_cc.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_Pieri_star_star
import Theorems.hex_a5.hex_c2.Thm_Formalism_L2_Col_BasePi_star_ne_zero
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_39.hex_23.Thm_Formalism_L2_SG_Pf_LatDict_crd_smul
import Theorems.hex_8c.hex_9a.Thm_Formalism_L2_SG_Pf_crd_add
import Theorems.hex_49.hex_6d.Thm_Formalism_L2_SG_Pf_crd_smul
import Theorems.hex_e0.hex_64.Thm_Formalism_L2_SG_Pf_crd_surj
import Theorems.hex_0d.hex_1f.Thm_Formalism_L2_SG_TermOp_Vanish_crd_surj
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_7a.hex_a6.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_symm
import Theorems.hex_62.hex_16.Thm_Formalism_MainNotions_LatticeVariant_crd_add
import Theorems.hex_d2.hex_f9.Thm_Formalism_MainNotions_LatticeVariant_crd_map
import Theorems.hex_c1.hex_5c.Thm_Formalism_MainNotions_LatticeVariant_crd_smul
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_e3.hex_ff.Thm_GlobalTheory_AffineThickening_Lifts_mul_zero
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_df.hex_a4.Thm_GlobalTheory_BigTop_PtAt_Realised_sp
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_fa.hex_32.Thm_GlobalTheory_FockPair_crd_add
import Theorems.hex_1d.hex_f2.Thm_GlobalTheory_FockPair_crd_smul
import Theorems.hex_50.hex_2a.Thm_GlobalTheory_Forms_IsBalanced_smul_smul
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_7b.hex_6b.Thm_GlobalTheory_GalTheta_IsTr_single
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_5a.hex_ba.Thm_GlobalTheory_GoodCharsCompare_Tr_symm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_3a.hex_8d.Thm_GlobalTheory_HermLocDualBasis_form_smul_left
import Theorems.hex_2c.hex_26.Thm_GlobalTheory_HermLocDualBasis_form_smul_right
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_77.hex_75.Thm_GlobalTheory_HypPairLat_form_smul_left
import Theorems.hex_36.hex_1d.Thm_GlobalTheory_HypPairLat_form_smul_right
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_6c.hex_7d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SplitPlaceUnitaryEvaluation_SplitRepresentatives_cm
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_b7.hex_a7.Thm_GlobalTheory_KTowerPlane_form_gram
import Theorems.hex_b0.hex_30.Thm_GlobalTheory_KTowerPlane_form_single
import Theorems.hex_08.hex_8c.Thm_GlobalTheory_KTowerPlane_form_smul_left
import Theorems.hex_23.hex_e8.Thm_GlobalTheory_KTowerPlane_form_smul_right
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_9b.hex_e4.Thm_GlobalTheory_LatVac_DualLoc_form_smul_left
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_d0.hex_51.Thm_GlobalTheory_Mem_Col2_AdT_CongE_symm
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_67.hex_24.Thm_GlobalTheory_PlaneSkewDual_form_smul_right
import Theorems.hex_26.hex_34.Thm_GlobalTheory_PlaneSkewSplit_form_smul_left
import Theorems.hex_5c.hex_c3.Thm_GlobalTheory_PlaneSkewSplit_form_smul_right
import Theorems.hex_5b.hex_c4.Thm_GlobalTheory_PlaneSkew_form_smul_left
import Theorems.hex_94.hex_cd.Thm_GlobalTheory_PlaneSkew_form_smul_right
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_31.hex_42.Thm_GlobalTheory_RightRegFund_map_one
import Theorems.hex_00.hex_93.Thm_GlobalTheory_RowLev_Red_map_one
import Theorems.hex_5e.hex_a5.Thm_GlobalTheory_SW_crd_add
import Theorems.hex_b5.hex_87.Thm_GlobalTheory_SW_crd_smul
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_7d.hex_64.Thm_GlobalTheory_SgSpan_form_smul_left
import Theorems.hex_04.hex_27.Thm_GlobalTheory_SgSpan_form_smul_right
import Theorems.hex_de.hex_9c.Thm_GlobalTheory_SiegelNormalForm_form_single
import Theorems.hex_0a.hex_9e.Thm_GlobalTheory_SkewLocDual_form_smul_left
import Theorems.hex_1b.hex_66.Thm_GlobalTheory_SkewLocDual_form_smul_right
import Theorems.hex_fe.hex_e5.Thm_GlobalTheory_SkewSplitDual_form_smul_right
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_a3.hex_4c.Thm_GlobalTheory_TensHead_MinStab_map
import Theorems.hex_c8.hex_bf.Thm_GlobalTheory_ThFr_IsSamePt_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_46.hex_ad.Thm_GlobalTheory_TraceCorrection_form_smul_left
import Theorems.hex_42.hex_98.Thm_GlobalTheory_TraceCorrection_form_smul_right
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_20.hex_d3.Thm_GlobalTheory_UnitarySwap_form_single
import Theorems.hex_5b.hex_71.Thm_GlobalTheory_VolHeckeCheck_isomEmb_inj
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_0a.hex_b8.Thm_P2M_GlobalTheory_SW_Nbr_Int__symm_b5c59deb8a7e
import Theorems.hex_c2.hex_5c.Thm_PI_KEX_form_single
import Theorems.hex_93.hex_bd.Thm_PI_KoszulExact_form_single
import Theorems.hex_cb.hex_eb.Thm_PI_VolStabS_PositiveNearLattice_crd_map
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta IsDedekindDomain NumberField Finset
open Formalism.DivisionValues (vw)
open Formalism.L2.Host (HChar)
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest
open GlobalTheory.CMVal (IsHeckeL)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
open GlobalTheory.SqTop
open GlobalTheory.ConstRatio (NegIdx Factor)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.HermitianSkewAdaptation
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.PlaneSkew
open GlobalTheory.AdelicU (IsSplitBasis)
open scoped Matrix
open GlobalTheory.SqStepK GlobalTheory.SqStepBig
variable {D : D7}
namespace GlobalTheory.HermitianSkewAdaptation
theorem _root_.solution {S S₁ : HSp D} {Λ Λ₁ ι x y} (hs : PlaneSplit S S₁ Λ Λ₁ ι x y) {ε : D.host.E →+* D.host.E}
    (hε : ∀ a, ε (ε a) = a) {c : D.host.E} (hc : c ≠ 0) (Y : Spc D.host.F D.host.E S.rank) (Y₁ : Spc D.host.F D.host.E S₁.rank)
    (hJ : ∀ u v, form D.sp.cm.sig Y.J (crd ε S u) (crd ε S v) = c * ε (S.hD u v))
    (hJ₁ : ∀ u v, form D.sp.cm.sig Y₁.J (crd ε S₁ u) (crd ε S₁ v) = c * ε (S₁.hD u v))
    (hL : ∀ z, crd ε S z ∈ Y.L ↔ InLat S Λ z) (hL₁ : ∀ z, crd ε S₁ z ∈ Y₁.L ↔ InLat S₁ Λ₁ z) :
    ∃ x' y' ι', IsSum D.sp.cm.sig Y Y₁ x' y' ι' ∧ form D.sp.cm.sig Y.J y' x' ≠ 0 := by
  obtain ⟨-, hι, hxx, hyy, hxy, ho, hlow, hsp⟩ := hs
  have hσ : ∀ a, D.sp.cm.sig a = star a := fun _ => rfl
  have hc' : star c ≠ 0 := star_ne_zero.2 hc
  refine ⟨crd ε S x, (star c)⁻¹ • crd ε S y, (LinearMap.toMatrix S₁.frame S.frame ι).map ε,
    ⟨?_, ?_, ?_, fun u => ?_, ?_, fun u => ?_, fun z hz => ?_, fun u u' h => ?_⟩, ?_⟩
  · rw [hJ, hxx, map_zero, mul_zero]
  · rw [form_smul_left, form_smul_right, hJ, hyy, map_zero, mul_zero, mul_zero, mul_zero]
  · rw [form_smul_right, hJ, hxy, map_one, mul_one, map_inv₀, hσ, star_star, inv_mul_cancel₀ hc]
  · obtain ⟨u, rfl⟩ := crd_surj hε S₁ u
    rw [crd_map, form_smul_right, hJ, hJ, (ho u).1, (ho u).2, map_zero, mul_zero, mul_zero]
    exact ⟨rfl, rfl⟩
  · refine Matrix.ext fun i j => ?_
    refine (GlobalTheory.KTowerPlane.form_single (σ := D.sp.cm.sig) _ i j).symm.trans
      (Eq.trans ?_ (GlobalTheory.KTowerPlane.form_single (σ := D.sp.cm.sig) Y₁.J i j))
    rw [GlobalTheory.KTowerPlane.form_gram]
    obtain ⟨u, hu⟩ := crd_surj hε S₁ (Pi.single i 1)
    obtain ⟨v, hv⟩ := crd_surj hε S₁ (Pi.single j 1)
    rw [← hu, ← hv, crd_map, crd_map, hJ, hJ₁, HSpace.hD, HSpace.hD, hι]
  · obtain ⟨u, rfl⟩ := crd_surj hε S₁ u
    rw [crd_map, hL, hL₁, hlow]
  · obtain ⟨z, rfl⟩ := crd_surj hε S z
    obtain ⟨s, r, u, h1, h2, h3, rfl⟩ := hsp z ((hL z).1 hz)
    have e : (ε r * star c) • (star c)⁻¹ • crd ε S y = crd ε S (r • y) := by
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ hc', mul_one, crd_smul]
    refine ⟨ε s, ε r * star c, crd ε S₁ u, ?_, ?_, (hL₁ u).2 h3, ?_⟩
    · rw [← crd_smul]; exact (hL _).2 h1
    · rw [e]; exact (hL _).2 h2
    · rw [e, crd_map, crd_add, crd_add, crd_smul]
  · obtain ⟨u, rfl⟩ := crd_surj hε S₁ u
    obtain ⟨u', rfl⟩ := crd_surj hε S₁ u'
    rw [crd_map, crd_map] at h
    rw [isomEmb_inj hι (crd_inj ε S h)]
  · rw [form_smul_left, hJ, hD_swap, hxy, star_one, map_one, mul_one]
    exact mul_ne_zero (inv_ne_zero hc') hc
end GlobalTheory.HermitianSkewAdaptation
