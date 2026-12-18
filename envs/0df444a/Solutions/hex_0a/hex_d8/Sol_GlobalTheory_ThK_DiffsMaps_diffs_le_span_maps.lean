-- Prove2me | solution 1 for GlobalTheory.ThK.DiffsMaps.diffs_le_span_maps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T06:26:37.161148+00:00
-- url     : https://prove2.me/submissions/04d90fd0-8a8c-4826-aacb-927b9d1c1bb6

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_5e.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsINeZeroKind
import Definitions.hex_4d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorPureTensorComponentAtPlace
import Definitions.hex_55.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolMatchLinearCombination
import Definitions.hex_00.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKernelCoinvariantStatement
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_5c.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleLocalActionAtSpecialPlaceStatement
import Definitions.hex_12.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPolynomialFiniteCompactStableStatement
import Definitions.hex_05.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaFactorizationStatement
import Definitions.hex_3c.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleInnerUnitaryCompatibleStatement
import Definitions.hex_25.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairThetaLocalGlobalStatement
import Definitions.hex_a0.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalMatchingExistsStatement
import Definitions.hex_85.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferencesSpanIntertwiners
import Theorems.hex_a8.hex_76.Thm_GlobalTheory_ThK_DiffsMaps_zeroMatch
import Theorems.hex_0e.hex_cb.Thm_GlobalTheory_ThK_DiffsMaps_zeroMatch_sum
import Theorems.hex_0e.hex_3a.Thm_GlobalTheory_ThK_DiffsMaps_eqD
import Theorems.hex_ec.hex_c4.Thm_GlobalTheory_ThK_DiffsMaps_sumD
import Theorems.hex_f4.hex_e0.Thm_GlobalTheory_ThK_DiffsMaps_exists_strictHenselian_absolutely_closed_local_ring
import Theorems.hex_9d.hex_c8.Thm_Formalism_BasicNotions_D7_NodeGap_mono
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_f3.hex_52.Thm_Formalism_FourierDecayAlt_P_AdmissibleLieWords_dif
import Theorems.hex_14.hex_fc.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_mono
import Theorems.hex_24.hex_93.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_mono
import Theorems.hex_a2.hex_f2.Thm_Formalism_FourierDecayAlt_P_JFxE_Rep_mono
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_4c.hex_b4.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Bd_mono
import Theorems.hex_ae.hex_fc.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Cl_mono
import Theorems.hex_a2.hex_8f.Thm_Formalism_FourierDecayAlt_P_Mx3_mono
import Theorems.hex_c1.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx4_mono
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_e4.hex_16.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mono
import Theorems.hex_2f.hex_dc.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mono
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_8c.hex_3d.Thm_Formalism_FourierDecayAlt_P_Qx7_AllP_mono
import Theorems.hex_85.hex_8b.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_mono
import Theorems.hex_e7.hex_66.Thm_Formalism_FourierDecayAlt_P_Ux5_EB_mono
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_6d.hex_e4.Thm_Formalism_L2_Col_ZSubHasBlocks_mono
import Theorems.hex_37.hex_99.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SB
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_3c.hex_f5.Thm_Formalism_MainNotions_ColumnSystems_Closed_mono
import Theorems.hex_71.hex_69.Thm_Formalism_MainNotions_ColumnSystems_InWin_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_d9.hex_97.Thm_Formalism_MainNotions_FormalGroupSystem_Pend_LowAt_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_c9.hex_c7.Thm_Formalism_MainNotions_Gaps_LevGap_CongAt_mono
import Theorems.hex_bd.hex_a5.Thm_Formalism_MainNotions_S_LargeEv_mono
import Theorems.hex_39.hex_1c.Thm_Formalism_MainNotions_S_OwnEv_mono
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_31.hex_97.Thm_GlobalTheory_AmpleLocal_Gen_mono
import Theorems.hex_5b.hex_81.Thm_GlobalTheory_AmpleLocal_Pack_mono
import Theorems.hex_5b.hex_11.Thm_GlobalTheory_AmpleLocal_Sc_mono
import Theorems.hex_1f.hex_78.Thm_GlobalTheory_ArchDecay_HeisArch_exists_strictHenselian_absolutely_closed_local_ring
import Theorems.hex_4b.hex_cf.Thm_GlobalTheory_Chamber_IsOrth_mono
import Theorems.hex_c4.hex_fd.Thm_GlobalTheory_Chamber_IsPar_mono
import Theorems.hex_4a.hex_68.Thm_GlobalTheory_Cont_IsMerExt_mono
import Theorems.hex_9e.hex_a1.Thm_GlobalTheory_Core_Rk_PhiInt_mono
import Theorems.hex_a5.hex_72.Thm_GlobalTheory_Core_Rk_Pts_RKRoomOver_mono
import Theorems.hex_1f.hex_a2.Thm_GlobalTheory_Core_Rk_Pts_RKWeakOver_mono
import Theorems.hex_6f.hex_ef.Thm_GlobalTheory_Core_Rk_Pts_SomeAt_mono
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_05.hex_f0.Thm_GlobalTheory_EX_HostVal_mono
import Theorems.hex_97.hex_82.Thm_GlobalTheory_FinFactor_Loc_symm
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_GKModule_IsAdmissibleSub_mono
import Theorems.hex_7a.hex_5a.Thm_GlobalTheory_GaugeEx_HermMod_Scales_id
import Theorems.hex_f7.hex_18.Thm_GlobalTheory_Grow_ModGrowthExp_mono
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_b6.hex_55.Thm_GlobalTheory_HilbertRecip_Over_mono
import Theorems.hex_b7.hex_2d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PlaceLogThetaBounds_StepBound_sq_mono
import Theorems.hex_21.hex_0d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ShiftMapsUpDown_IsVacuum_mono
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_f3.hex_46.Thm_GlobalTheory_Mem_Col2_LevOk_mono
import Theorems.hex_22.hex_a8.Thm_GlobalTheory_OneFunctional_Iso_symm
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_b4.hex_bc.Thm_GlobalTheory_RootEx_Supp_Bd_mono
import Theorems.hex_47.hex_a9.Thm_GlobalTheory_RowPar_LocWIndep_at
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_35.hex_25.Thm_GlobalTheory_ThetaDenom_IsMulInt_mono
import Theorems.hex_67.hex_ed.Thm_GlobalTheory_ThetaFacW_CoinvLe_mono
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_18.hex_13.Thm_PI_UnitaryCorollaryDerivatives_CRH_dif
import Theorems.hex_69.hex_02.Thm_PI_UnitaryGroupMassFormula_UsCompose_Bd_mono
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.DiffsMaps
open scoped Classical
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {a a' : ℕ} {B : Base F E} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W}
  {R : RealMaps F a a'} {Rf : FinMaps F a a'}
variable (hK : KP) (hM : IsMatched B G X om om' R Rf) (c : ℂ)
include hK hM
omit hK hM
namespace GlobalTheory.ThK.DiffsMaps
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a a' : ℕ)
    (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W) (R : RealMaps F a a') (Rf : FinMaps F a a'),
    IsMatched B G X om om' R Rf → ∀ c : ℂ, Diffs B G X om om' R Rf c ≤ Submodule.span ℂ {f | ∃ T : Rf.Pi B.v₁ →ₗ[ℂ] (UA σ G.W.J → ℂ),
      (∀ ξ, T ξ ∈ Diffs B G X om om' R Rf c) ∧
      (∀ y ∈ UAt σ G.W (evFin F B.v₁), ∀ φ ∈ SB (Fin a' × Fin (a + a') → Fv F B.v₁), ∀ φ₁ ∈ SB (Fin a' × Fin (a + a') → Fv F B.v₁),
        Acts (evFin F B.v₁) (om' (1, y)) φ φ₁ → ∀ h, T (Rf.p' B.v₁ φ₁) h = T (Rf.p' B.v₁ φ) (h * y)) ∧ ∃ ξ, f = T ξ} := by
  intro hK F E _ _ _ _ _ σ B a a' G X om om' R Rf hM c
  rw [Diffs, Submodule.span_le]
  rintro f ⟨Φ, Φ', hS, hP, rfl⟩
  obtain ⟨T₀, -, m, m', fv, φv, fw, φw, -, hw, -, hΦ', -⟩ := id hP
  have hfam : ∀ j, GlobalTheory.BigNZ.Fam G.M' (φw j) := fun j =>
    ⟨(hw j).2.1, T₀.eventually_cofinite_notMem.mono fun v hv => (hw j).2.2 v hv⟩
  choose Tj hT1 hT2 hT3 using fun j => exists_strictHenselian_absolutely_closed_local_ring hK hM c (hw j).1 (hfam j)
  choose ζ Ψ hζ hζp hΨ hSo hTeq using fun j => hT3 j (Rf.p' B.v₁ (φw j B.v₁))
  obtain ⟨hPs, hSs, hDs⟩ := sumD hK hM c Finset.univ Ψ
    (fun j => GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure (fw j) (Function.update (φw j) B.v₁ (ζ j))) (fun j _ => hΨ j) (fun j _ => hSo j)
  have e : dif G om om' c Φ Φ' = dif G om om' c (∑ j, Ψ j)
      (∑ j, GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure (fw j) (Function.update (φw j) B.v₁ (ζ j))) := by
    refine eqD hK hM c hP hS hPs hSs ?_
    rw [hΦ', Finset.smul_sum, ← Finset.sum_add_distrib]
    refine zeroMatch_sum hM _ _ fun j _ => ?_
    have := zeroMatch hM (hw j).1 (hfam j) ((hw j).2.1 B.v₁) (hζ j) (hζp j).symm
    rwa [Function.update_eq_self] at this
  change dif G om om' c Φ Φ' ∈ _
  rw [e, hDs]
  exact Submodule.sum_mem _ fun j _ => Submodule.subset_span ⟨Tj j, hT1 j, hT2 j, _, (hTeq j).symm⟩
end GlobalTheory.ThK.DiffsMaps
