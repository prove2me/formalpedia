-- Prove2me | solution 1 for GlobalTheory.WeilWordGrowth.words_pointwise
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:28:50.25072+00:00
-- url     : https://prove2.me/submissions/a0ba57c8-f585-42d4-b3ad-7a80ec6cc17e

import Mathlib
import Definitions.hex_1e.hex_28.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_SqNormIntegralFundamentalDomainEqL2NormSq
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_45.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilRepThetaFunctionPolynomialGrowthRealPoints
import Definitions.hex_06.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicHeightGrowthOfCosetGrowthUnitaryPair
import Definitions.hex_3a.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOpenLevelFixingThetaFunction
import Definitions.hex_5e.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisOApplyZero
import Definitions.hex_30.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompAtMtEqInfMat
import Definitions.hex_36.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DRhoSumAndSobOLe
import Definitions.hex_74.hex_50.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsModGrowthExpLeNormInfPow
import Definitions.hex_e3.hex_53.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsFinNormComparison
import Definitions.hex_48.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemLatOIffExistsActO
import Definitions.hex_f0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfLintegralEqZero
import Definitions.hex_fe.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeisenbergWordsWeilOperatorSupNormPolynomialGrow
import Theorems.hex_d0.hex_ed.Thm_GlobalTheory_WeilWordGrowth_wordAct_add
import Theorems.hex_11.hex_16.Thm_GlobalTheory_WeilWordGrowth_wordAct_smul
import Theorems.hex_2d.hex_35.Thm_GlobalTheory_WeilWordGrowth_wordAct_sum
import Theorems.hex_6e.hex_71.Thm_GlobalTheory_WeilWordGrowth_om_pointwise
import Theorems.hex_04.hex_86.Thm_GlobalTheory_WeilWordGrowth_heisDer_om
import Theorems.hex_5b.hex_37.Thm_GlobalTheory_WeilWordGrowth_norm_moveDir_le
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_49.hex_5d.Thm_GlobalTheory_Grow_IsQuotIntL1_zero
import Theorems.hex_72.hex_cc.Thm_GlobalTheory_Grow_RapidDec_zero
import Theorems.hex_3d.hex_03.Thm_GlobalTheory_Grow_normInf_le_height
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_67.hex_16.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LieAlgebraExponentialFamilies_one_le_height
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_da.hex_18.Thm_GlobalTheory_Mem_AutSpace_normInf_nonneg
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_6c.hex_77.Thm_GlobalTheory_OrientedHeis_theta_add
import Theorems.hex_94.hex_4a.Thm_GlobalTheory_OrientedHeis_theta_dRho
import Theorems.hex_82.hex_47.Thm_GlobalTheory_OrientedHeis_theta_smul
import Theorems.hex_9f.hex_77.Thm_GlobalTheory_Size_theta_finsetSum
import Theorems.hex_34.hex_e3.Thm_GlobalTheory_Size_wordAct_append
import Theorems.hex_54.hex_37.Thm_GlobalTheory_SmoothForms_normInf_nonneg
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_4c.hex_1b.Thm_Reformulated_AutPerF_Ainf_theta_smul
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_4e.hex_96.Thm_Reformulated_AutPerF_BdRPlus_theta_smul
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.WeilWordGrowth
open GlobalTheory.Size Formalism.MainNotions.StandardLattice GlobalTheory.OrientedHeis GlobalTheory.FockCompare
namespace GlobalTheory.WeilWordGrowth
theorem _root_.solution (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (V W : HSp D) (χS χT : (AE D)ˣ →* Circle)
    (ω : GA D V × GA D W →* Module.End ℂ (WO V W → ℂ)) (hω : IsWeilDatumO ψ V W χS χT ω) (θ : InfFam D)
    (hθ : IsInfFam θ) (k : ℕ) : ∃ A : ℕ, ∀ f, IsThetaFunO ψ V W f → ∃ c : ℝ, 0 ≤ c ∧
      ∀ (g : GA D V) (h : GA D W) (l : List (D.what₂.Tau × Fin W.rank × Fin V.rank × Bool)), l.length ≤ k → ∀ w,
        ‖wordAct (heisDer ψ θ) l (ω (g, h) f) w‖ ≤ c * (GlobalTheory.Grow.height V g * GlobalTheory.Grow.height W h) ^ A := by
  induction k with
  | zero =>
    obtain ⟨N, hN⟩ := om_pointwise D ψ V W χS χT ω hω θ hθ
    refine ⟨N, fun f hf => ?_⟩
    obtain ⟨c, hc0, hc⟩ := hN f hf
    refine ⟨c, hc0, fun g h l hl w => ?_⟩
    have e : l = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hl)
    subst e
    exact hc g h w
  | succ k ih =>
    obtain ⟨A, hA⟩ := ih
    obtain ⟨C3, hC3⟩ := GlobalTheory.Grow.normInf_le_height W hθ
    obtain ⟨C4, hC4⟩ := GlobalTheory.Grow.normInf_le_height V hθ
    refine ⟨A + 1, fun f hf => ?_⟩
    have hX : ∀ b : D.what₂.Tau × Fin W.rank × Fin V.rank × Bool, IsThetaFunO ψ V W (heisDer ψ θ b f) :=
      fun b => theta_dRho hθ hω.std b.1 _ hf
    choose cb hcb0 hcb using fun b : D.what₂.Tau × Fin W.rank × Fin V.rank × Bool => hA _ (hX b)
    obtain ⟨c0, hc00, hc0⟩ := hA f hf
    set cs : ℝ := ∑ b, cb b with hcs
    have cs0 : 0 ≤ cs := Finset.sum_nonneg fun b _ => hcb0 b
    set B : ℝ := |C3| * |C4| with hB
    have B0 : 0 ≤ B := by positivity
    refine ⟨c0 + (W.rank * V.rank : ℝ) * (2 * B * cs), by positivity, fun g h l hl w => ?_⟩
    set H : ℝ := GlobalTheory.Grow.height V g * GlobalTheory.Grow.height W h with hH
    have H1 : 1 ≤ H := one_le_mul_of_one_le_of_one_le (GlobalTheory.Grow.one_le_height V g) (GlobalTheory.Grow.one_le_height W h)
    have H0 : 0 ≤ H := zero_le_one.trans H1
    have HA : 0 ≤ H ^ A := pow_nonneg H0 A
    have hpow : H ^ A ≤ H ^ (A + 1) := pow_le_pow_right₀ H1 (Nat.le_succ A)
    rcases List.eq_nil_or_concat l with e | ⟨L, a, e⟩
    · subst e
      refine (hc0 g h [] (Nat.zero_le _) w).trans ?_
      have : 0 ≤ (W.rank * V.rank : ℝ) * (2 * B * cs) * H ^ (A + 1) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hpow hc00]
    · rw [List.concat_eq_append] at e
      subst e
      have hL : L.length ≤ k := by simpa using hl
      have hcoef : ∀ (i : Fin W.rank) (j : Fin V.rank),
          ‖moveDir θ a.1 g h (Matrix.single a.2.1 a.2.2.1 (if a.2.2.2 then Complex.I else 1)) i j‖ ≤ B * H := by
        intro i j
        refine (norm_moveDir_le θ a.1 g h a.2.1 a.2.2.1 a.2.2.2 i j).trans ?_
        have n3 := GlobalTheory.SmoothForms.normInf_nonneg (θ := θ) h
        have n4 := GlobalTheory.SmoothForms.normInf_nonneg (θ := θ) g
        have h3 : normInf θ W h ≤ |C3| * GlobalTheory.Grow.height W h :=
          (hC3 h).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (GlobalTheory.Grow.height_pos W h).le)
        have h4 : normInf θ V g ≤ |C4| * GlobalTheory.Grow.height V g :=
          (hC4 g).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (GlobalTheory.Grow.height_pos V g).le)
        calc normInf θ W h * normInf θ V g ≤ (|C3| * GlobalTheory.Grow.height W h) * (|C4| * GlobalTheory.Grow.height V g) :=
              mul_le_mul h3 h4 n4 (n3.trans h3)
          _ = B * H := by rw [hB, hH]; ring
      have term : ∀ (r : ℝ) (b : D.what₂.Tau × Fin W.rank × Fin V.rank × Bool), |r| ≤ B * H →
          ‖(r : ℂ) * wordAct (heisDer ψ θ) L (ω (g, h) (heisDer ψ θ b f)) w‖ ≤ B * H * (cs * H ^ A) := by
        intro r b hr
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        refine mul_le_mul hr ((hcb b g h L hL w).trans (mul_le_mul_of_nonneg_right ?_ HA)) (norm_nonneg _)
          (by positivity)
        exact Finset.single_le_sum (f := cb) (fun b _ => hcb0 b) (Finset.mem_univ b)
      have hT : ∀ (c : ℂ) b, IsThetaFunO ψ V W (c • ω (g, h) (heisDer ψ θ b f)) := fun c b =>
        theta_smul c (hω.om_pres _ _ (hX b))
      have e : wordAct (heisDer ψ θ) (L ++ [a]) (ω (g, h) f) = ∑ i, ∑ j,
          ((((moveDir θ a.1 g h (Matrix.single a.2.1 a.2.2.1 (if a.2.2.2 then Complex.I else 1)) i j).re : ℝ) : ℂ) •
              wordAct (heisDer ψ θ) L (ω (g, h) (heisDer ψ θ (a.1, i, j, false) f)) +
            (((moveDir θ a.1 g h (Matrix.single a.2.1 a.2.2.1 (if a.2.2.2 then Complex.I else 1)) i j).im : ℝ) : ℂ) •
              wordAct (heisDer ψ θ) L (ω (g, h) (heisDer ψ θ (a.1, i, j, true) f))) := by
        rw [wordAct_append]
        change wordAct (heisDer ψ θ) L (heisDer ψ θ a (ω (g, h) f)) = _
        rw [heisDer_om hω hθ g h a hf, wordAct_sum hω.std hθ L _ fun i =>
          theta_finsetSum _ fun j _ => theta_add (hT _ _) (hT _ _)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [wordAct_sum hω.std hθ L _ fun j => theta_add (hT _ _) (hT _ _)]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [wordAct_add hω.std hθ L (hT _ _) (hT _ _), wordAct_smul, wordAct_smul]
      rw [e]
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans
        (Finset.sum_le_sum fun j _ => (norm_add_le _ _).trans (add_le_add
          (term _ _ ((Complex.abs_re_le_norm _).trans (hcoef i j)))
          (term _ _ ((Complex.abs_im_le_norm _).trans (hcoef i j)))))).trans ?_)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have e2 : B * H * (cs * H ^ A) = B * cs * H ^ (A + 1) := by rw [pow_succ]; ring
      rw [e2]
      have : 0 ≤ c0 * H ^ (A + 1) := by positivity
      nlinarith
end GlobalTheory.WeilWordGrowth
