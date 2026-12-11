-- Prove2me | solution 1 for GlobalTheory.ClassSumSpanCore.classSumsSpan_of_pins_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T16:55:36.028023+00:00
-- url     : https://prove2.me/submissions/aa267ed5-baf1-4de3-a045-366feb3e86a3

import Mathlib
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_ae.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassSumsSpan
import Definitions.hex_77.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OscillatorModelExtensionSecond
import Definitions.hex_fc.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeEmbeddingIdealLevel
import Definitions.hex_a1.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelsAtRecordCore
import Definitions.hex_a5.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LettersEqFockVarsCore
import Definitions.hex_07.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrameConstantsOfCharacterisationCoreStatement
import Definitions.hex_89.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCuspFormClassSumNormalisedData
import Definitions.hex_32.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdelicLiftEqGeometricClassSumAllTuplesStatement
import Definitions.hex_c7.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockCoefficientMapExtremalEqPhaseSmulLettersStatement
import Definitions.hex_36.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKernelOneClassEqClassicalShortSeriesStatement
import Definitions.hex_40.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKernelFinitePointMemSpanRationalFormLiftsStatement
import Definitions.hex_0a.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassSumsSpanCuspFormsBaseTupleSecondField
import Theorems.hex_8b.hex_0d.Thm_GlobalTheory_ClassSumSpanCore_exists_point_phiIs_core
import Theorems.hex_f7.hex_89.Thm_GlobalTheory_ClassSumSpanCore_kernel_eq_shortVal
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_16.hex_77.Thm_Formalism_HC_D7_d4
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_b6.hex_1f.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_io
import Theorems.hex_a6.hex_00.Thm_Formalism_L2_PjFree_lieFac_pos
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_76.hex_d6.Thm_Formalism_L2_Pj_dom_wtA
import Theorems.hex_22.hex_4c.Thm_Formalism_L2_Pj_level_M
import Theorems.hex_92.hex_76.Thm_Formalism_L2_Pj_lieFac_pos
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d1.hex_07.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpTieAlg_key
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_35.hex_12.Thm_GlobalTheory_AdTh_SerOne_kernel_eq_shortVal
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_1c.hex_9a.Thm_GlobalTheory_CanonConn_exists_isNab_uncond
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_fe.hex_19.Thm_GlobalTheory_ClassSumRule_exists_cusp_isThClsD_core
import Theorems.hex_4b.hex_8e.Thm_GlobalTheory_ClassSumSpan_atDict_indep
import Theorems.hex_74.hex_8e.Thm_GlobalTheory_ClassSumSpan_dict_mem
import Theorems.hex_e5.hex_6f.Thm_GlobalTheory_ClassSumSpan_ep_ne_zero
import Theorems.hex_ba.hex_5d.Thm_GlobalTheory_ClassSumSpan_exists_split_move
import Theorems.hex_d9.hex_34.Thm_GlobalTheory_ClassSumSpan_goodEmbedding_baseEmbedding_coreData
import Theorems.hex_93.hex_25.Thm_GlobalTheory_ClassSumSpan_isUnf_unfO
import Theorems.hex_90.hex_6c.Thm_GlobalTheory_ClassSumSpan_mem_of_mul
import Theorems.hex_38.hex_65.Thm_GlobalTheory_ClassSumSpan_mem_span_of_map_mem
import Theorems.hex_ac.hex_ac.Thm_GlobalTheory_ClassSumSpan_raw_at_point
import Theorems.hex_9c.hex_0d.Thm_GlobalTheory_ClassSumSpan_rdU_mem_span_raw
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_32.hex_b3.Thm_GlobalTheory_FinWeil_IsHeis_ne_zero
import Theorems.hex_3e.hex_c2.Thm_GlobalTheory_FockCompare_Chart_sm
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_94.hex_0c.Thm_GlobalTheory_LevelAction_latEmb_iotaW
import Theorems.hex_25.hex_17.Thm_GlobalTheory_LevelTheta_Above_comp
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_6d.hex_47.Thm_GlobalTheory_MoveCalc_Carry_comp
import Theorems.hex_e4.hex_30.Thm_GlobalTheory_PinNum_numerics_of_pins
import Theorems.hex_b7.hex_67.Thm_GlobalTheory_PinnedData_latEmb_iotaW
import Theorems.hex_c3.hex_8d.Thm_GlobalTheory_PtId_cmpConst_ne_zero
import Theorems.hex_88.hex_b8.Thm_GlobalTheory_PtId_dict_cast
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fb.hex_ef.Thm_GlobalTheory_RealWeil_Good_sm
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_48.hex_d1.Thm_GlobalTheory_SW_HeckeId_Hyp_smul_mem
import Theorems.hex_c6.hex_c1.Thm_GlobalTheory_SW_TensVac_laws
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_6c.hex_56.Thm_GlobalTheory_SemicharIndep_smul_mem
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d8.hex_5f.Thm_GlobalTheory_SplitPlace_smul_mem
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_65.hex_57.Thm_GlobalTheory_T_exists_adelicLift_eq_geometric_classSum_all_tuples
import Theorems.hex_bf.hex_c4.Thm_GlobalTheory_T_exists_frameConstants_of_characterisationCore
import Theorems.hex_6f.hex_9c.Thm_GlobalTheory_T_fockCoefficientMap_extremal_eq_phase_smul_letters
import Theorems.hex_f9.hex_16.Thm_GlobalTheory_T_thetaKernel_finitePoint_mem_span_rationalFormLifts
import Theorems.hex_f5.hex_da.Thm_GlobalTheory_T_thetaKernel_oneClass_eq_classicalShortSeries
import Theorems.hex_c8.hex_bf.Thm_GlobalTheory_ThFr_IsSamePt_symm
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
import Theorems.hex_61.hex_61.Thm_GlobalTheory_ThetaFn_HasAnConst_ne_zero
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_4f.hex_ed.Thm_GlobalTheory_ZM_NearBuild_FibData_comp
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_06.hex_95.Thm_GlobalTheory_ZM_UnivProp_TBy_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_75.hex_18.Thm_GlobalTheory_chartIndependence_unconditional
import Theorems.hex_0a.hex_b8.Thm_P2M_GlobalTheory_SW_Nbr_Int__symm_b5c59deb8a7e
import Theorems.hex_73.hex_b2.Thm_P2M_GlobalTheory_SW_RecSum_what__64d88fdf33d4
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.ClassSumSpanCore
open NumberField Matrix IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level Host
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct Classical
open GlobalTheory.ClassSumSpan
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : Formalism.L2.DIV.FamIn D.what₂.LL G Pl0 T0 D.R.m}
  (T : CoreJ D) [Algebra T.Q.c.F D.what₂.LL] (R : RealDat D A T.Q.c.F) (F : Face D A)
  (κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)) (v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec)
set_option maxHeartbeats 2000000
namespace GlobalTheory.ClassSumSpanCore
theorem _root_.solution (hR : GlobalTheory.Hk3.Core R F) (ht : TieIn T R κ v₀) (hio : IoExt R) (hsz : 8 * D.R.f * D.R.r + 4 ≤ D.R.nV)
    (i : Fin D.R.m) (O : OMDat T.toCore R i Unit (fun _ => A.μ0))
    (hP : O.Pins (κ i) (v₀ i (sg0 D A)) (iotaW T i) (T.x₀ ((i : ℕ) + 1) O.s0)) : GlobalTheory.OneMapAll.ClassSumsSpan O (κ i) := by
  intro f hf
  have hT := ht.laws
  have hCI := GlobalTheory.chartIndependence_unconditional
  have hrk : (Vc D i).rank = D.R.nV := D.sp.V_rank _ (Nat.le_add_left _ _) i.2
  have hn : (κ i).n = (Vc D i).rank := (ht.kap i (D.eTau.symm 1)).2.2.trans hrk.symm
  have hV := hP.lift.std
  obtain ⟨cc, hcc⟩ := GlobalTheory.T.exists_frameConstants_of_characterisationCore hCI D G Pl0 T0 A T R F κ v₀ hR ht i _ _ O hP
  obtain ⟨u, hu, -, -, hser⟩ := GlobalTheory.T.exists_adelicLift_eq_geometric_classSum_all_tuples hCI D G Pl0 T0 A T R F κ v₀ hR ht hio i _ _ O hP cc hcc
  obtain ⟨h1', h2', -⟩ := GlobalTheory.PtId.dict_cast T hT _ (inR i) O.s0 (goodEmbedding_baseEmbedding_coreData O) (Wc D i) O.hV (rank_Wc i)
  obtain ⟨δ, hδ⟩ := GlobalTheory.T.thetaKernel_oneClass_eq_classicalShortSeries D G Pl0 T0 A _ R F hR i hV _ _ (iotaW T i) h1' h2'
  obtain ⟨ka, hka, hio'⟩ := GlobalTheory.T.fockCoefficientMap_extremal_eq_phase_smul_letters D G Pl0 T0 A T R F κ v₀ hR ht hio i _ _ O hP
  have hex := GlobalTheory.ClassSumRule.exists_cusp_isThClsD_core hCI D G Pl0 T0 A T R F κ v₀ hR ht i _ _ O hP ()
  obtain ⟨w₀, -, hw₀, -⟩ := (ht.hv₀ i (sg0 D A)).2 rfl (hio i)
  have hw₁ : (fun ρ => (w₀ ρ : (R.MW i (sg0 D A)).sm ρ)) = v₀ i (sg0 D A) := funext hw₀
  obtain ⟨x1, hx1, hφ⟩ := exists_point_phiIs_core D G Pl0 T0 A _ R F hR i hV T.Q.H _ T.Q.l O.c' (iotaW T i) _
    (GlobalTheory.PinnedData.latEmb_iotaW T hT i) (hP.tuple ()).half
  obtain ⟨st, nab, hnab⟩ := GlobalTheory.CanonConn.exists_isNab_uncond _ _ _ _ (T.Q.Xo ((i : ℕ) + 1)) O.c'
  obtain ⟨hb, h2, -, -, hM⟩ := hP.bad ()
  rw [← level_M T.toCore hT.toLawsM] at hM
  obtain ⟨h, J', hrep, hpe, -, hpl⟩ := (hP.tuple ()).reps
  have h1 : 1 ≤ (T.Q.Dw ((i : ℕ) + 1)).p + (T.Q.Dw ((i : ℕ) + 1)).q :=
    (isUnf_unfO hT O).1 ▸ ((GlobalTheory.PinNum.numerics_of_pins D T.Q hT.pins).2.2.2.2.2.2 _ (inR i)).2.1
  have hev : Even (Vc D i).rank := hn ▸ (dom_wtA (κ i)).2
  have hr := hP.io.2.choose_spec.2.2.1
  have ha : ∀ g, cc (O.dict g).1 * (lieFac (T.Q.Dw ((i : ℕ) + 1)) (xiR D) (wtA (κ i)) : ℂ) * O.mu g ≠ 0 := fun g =>
    mul_ne_zero (mul_ne_zero (norm_ne_zero_iff.1 (by rw [hcc.1]; exact one_ne_zero)) (by exact_mod_cast (lieFac_pos _ _ _).ne'))
      (norm_ne_zero_iff.1 (((hT.muUnit _ (inR i) _ (goodEmbedding_baseEmbedding_coreData O)).2.1 _).trans_ne one_ne_zero))
  have hu0 : u ≠ 0 := norm_ne_zero_iff.1 (hu.trans_ne one_ne_zero)
  have hu0' := GlobalTheory.PtId.cmpConst_ne_zero (D := D) (norm_ne_zero_iff.1 (hka.trans_ne one_ne_zero)) δ
    (GlobalTheory.PtId.degW (T.Q.Dw ((i : ℕ) + 1)) (wtA (κ i)))
  have hl0 : (lieFac (T.Q.Dw ((i : ℕ) + 1)) (xiR D) (wtA (κ i)) : ℂ) ≠ 0 := by exact_mod_cast (lieFac_pos _ _ _).ne'
  refine mem_span_of_map_mem ((atDict O).comp (rdU (unfO O))) _ (atDict_indep hT O (κ i)) (fun _ hg => hg.1) hf ?_
  have hraw := Submodule.apply_mem_span_image_of_mem_span (atDict O)
    (rdU_mem_span_raw hT O (κ i) hn (hrk ▸ hsz) nab hnab hb x1 hx1 hf)
  refine Submodule.span_le.2 ?_ hraw
  rintro _ ⟨_, ⟨s, ⟨hs, Λ, N, P, c1, c2, c3, c4, c5, c6⟩, rfl⟩, rfl⟩
  obtain ⟨h', Λ', N', P', z, d1, d2, d3, d4, d5, d6⟩ := exists_split_move (Vc D i) hV.1 hV.2 nab h1 hnab hev hb h2 hM
    c1 c2 c3 c4 c5 (phiHat O.c' (indPhi O.c' x1))
  obtain ⟨v, rfl⟩ := hr.ge (Submodule.subset_span d5.1)
  have hep := ep_ne_zero (Vc D i) hV.1 hV.2 O.c' (hP.ep ()).2 (fun cc c0 c2 h0 => by
    have := (hP.tuple ()).B cc c0 c2
    rw [h0, map_zero] at this
    refine mul_ne_zero (Units.ne_zero _) ?_ this.symm
    exact_mod_cast (Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h =>
      c0 (Ideal.absNorm_eq_zero_iff.1 h)))).ne') d1 d4
  let _ : Algebra O.c'.F ℂ := (inC O.c').toAlgebra
  choose t t1 t2 using fun g => d6 ℂ _ _ (raw_at_point nab hnab c1 c3 c4 c5 _ hs c6 ℂ
    (GlobalTheory.Dict.unC (Formalism.L2.PjFree.Unf.ofPj (unfO O)) (O.dict g).1 ⟨(O.dict g).2, dict_mem hT O g⟩))
  have e : atDict O (rdU (unfO O) s) = inC O.c' z • t := funext fun g => (dif_pos (dict_mem hT O g)).trans (t2 g)
  rw [SetLike.mem_coe, e]
  refine Submodule.smul_mem _ _ (mem_of_mul ha (mul_ne_zero (mul_ne_zero hu0' (inv_ne_zero hl0)) ((map_ne_zero (inC O.c')).2 hep))
    (GlobalTheory.T.thetaKernel_finitePoint_mem_span_rationalFormLifts D G Pl0 T0 A _ R F hR i A.μ0 hV h' d1.1 (O.c0' v) w₀) (fun x₀ => ?_) fun g => ?_)
  · obtain ⟨x, hx⟩ := hpe x₀
    obtain ⟨f', hf', hcl⟩ := hex x
    refine ⟨u • atDict O (rdU (unfO O) f'), Submodule.smul_mem _ _
      (Submodule.subset_span ⟨f', ⟨hf', x, (hpl x).2 ⟨x₀, hx⟩, hcl⟩, rfl⟩), fun g => ?_⟩
    have := hser () h J' hrep _ x hx f' hf'.1 hcl g
    rw [one_mul, ← hw₁] at this
    have key : ∀ a b c d : ℂ, u * a * b * c * d = a * b * c * (u * d) := fun a b c d => by ring
    exact this.trans (key _ _ _ _)
  · refine (kernel_eq_shortVal hR ht O hP hio' hδ hcc _ hφ nab hnab h' Λ' N' d1 d2 d3 d4 w₀ hw₀ v g (dict_mem hT O g)
      (t g) (t1 g)).trans ?_
    have key : ∀ c a l m e t : ℂ, l ≠ 0 → c * a * m * e * t = c * l⁻¹ * e * (a * l * m) * t := fun c a l m e t hl => by
      field_simp
    exact key _ _ _ _ _ _ hl0
end GlobalTheory.ClassSumSpanCore
