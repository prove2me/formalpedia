-- Prove2me | solution 2 for GlobalTheory.SignsAtTypePrimes.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T02:04:17.753677+00:00
-- url     : https://prove2.me/submissions/ec6be75e-df0b-425e-b215-63c1c14046fb

import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_42.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StandardAddCharPlaceIdempotentDivPrime
import Definitions.hex_5a.hex_86.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColumnCharacterReductionEqExp
import Definitions.hex_11.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FockVectorsKilledHeisenbergAverageIsotropic
import Definitions.hex_5e.hex_44.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPlaceChartOfSplitIdempotent
import Definitions.hex_9b.hex_b8.Def_Formalism_LocalToGlobal_Divisibility_PsiWeilOfAbsNorm
import Definitions.hex_0a.hex_92.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_SignsG
import Definitions.hex_21.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ParabolicCharacterEqProdSuperdiagonalSum
import Theorems.hex_72.hex_c5.Thm_GlobalTheory_SignsAtTypePrimes_psiV_alg
import Theorems.hex_f9.hex_5d.Thm_GlobalTheory_SignsAtTypePrimes_psiV_int
import Theorems.hex_28.hex_dd.Thm_GlobalTheory_SignsAtTypePrimes_val_le_of_lt_one
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_71.hex_5b.Thm_Formalism_L2_DIV_absNorm_eq_of_res
import Theorems.hex_7e.hex_a2.Thm_Formalism_L2_DIV_psiTxt_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_ce.hex_1f.Thm_Formalism_L2_Indef_ColData_invZ_B
import Theorems.hex_99.hex_ca.Thm_Formalism_L2_Indef_ColData_invZ_sE
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_73.hex_24.Thm_Formalism_MainNotions_Gaps_LevGap_diagMap_apply
import Theorems.hex_c9.hex_52.Thm_Formalism_MainNotions_Gaps_LevGap_vecAt_same
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_c0.hex_f8.Thm_GlobalTheory_Glob_ExtraTie_ne_zero
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_e0.hex_6b.Thm_GlobalTheory_IdemModTwo_isSplitIdem_iff
import Theorems.hex_f6.hex_73.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CharacterValuation_UnitAt_ne_zero
import Theorems.hex_92.hex_9d.Thm_GlobalTheory_IsLatticeEmb_extend_apply
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_ee.hex_93.Thm_GlobalTheory_Mem_Col2_xiDet_one
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_cb.hex_28.Thm_GlobalTheory_Mem_TypePrimes_Red_absNorm_and_unram
import Theorems.hex_98.hex_09.Thm_GlobalTheory_Mem_TypePrimes_Red_exists_hostXi0_inverse_integer
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_31.hex_92.Thm_GlobalTheory_SkewModel_hypForm_apply
import Theorems.hex_de.hex_c0.Thm_GlobalTheory_SplitChart_chart_comp
import Theorems.hex_b6.hex_76.Thm_GlobalTheory_SplitHecke_isInt_Ov
import Theorems.hex_5b.hex_07.Thm_GlobalTheory_ThetaSupport_char_trace
import Theorems.hex_20.hex_a0.Thm_GlobalTheory_ThetaSupport_psiV_add
import Theorems.hex_70.hex_38.Thm_GlobalTheory_ThetaSupport_val_lt_one_of_mem
import Theorems.hex_5b.hex_30.Thm_GlobalTheory_latticeIsogeny_latticePoint
import Theorems.hex_4d.hex_95.Thm_GlobalTheory_latticePointEquiv_mk
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_3e.hex_e3.Thm_GlobalTheory_polyDerivLinear_apply
import Theorems.hex_95.hex_87.Thm_GlobalTheory_polyDeriv_C
import Theorems.hex_c7.hex_2e.Thm_GlobalTheory_polyDeriv_monomial
import Theorems.hex_6e.hex_33.Thm_GlobalTheory_polyDeriv_one
import Theorems.hex_5a.hex_23.Thm_GlobalTheory_polyDeriv_zero
import Theorems.hex_ab.hex_26.Thm_GlobalTheory_polyDeriv_zero_fun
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
import Theorems.hex_f9.hex_85.Thm_P2M_Formalism_L2_Indef_ColData_invZ___f21f866b969d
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
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_c0.hex_69.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_succ
import Theorems.hex_18.hex_09.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_zero
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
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
attribute [local simp] Formalism.L2.Indef.ColData.invZ_B
attribute [local simp] Formalism.L2.Indef.ColData.invZ_sE
attribute [local simp] Formalism.MainNotions.Gaps.LevGap.diagMap_apply
attribute [local simp] Formalism.MainNotions.Gaps.LevGap.vecAt_same
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.IsLatticeEmb.extend_apply
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.Mem.Col2.xiDet_one
attribute [local simp] GlobalTheory.SkewModel.hypForm_apply
attribute [local simp] GlobalTheory.latticeIsogeny_latticePoint
attribute [local simp] GlobalTheory.latticePointEquiv_mk
attribute [local simp] GlobalTheory.lineDerivList_nil
attribute [local simp] GlobalTheory.lineDerivList_zero
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.polyDerivLinear_apply
attribute [local simp] GlobalTheory.polyDeriv_C
attribute [local simp] GlobalTheory.polyDeriv_monomial
attribute [local simp] GlobalTheory.polyDeriv_one
attribute [local simp] GlobalTheory.polyDeriv_zero
attribute [local simp] GlobalTheory.polyDeriv_zero_fun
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
attribute [local simp] P2M_Formalism_L2_Indef_ColData_invZ___f21f866b969d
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.I2.actE_apply
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_succ
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_zero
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
noncomputable section
open GlobalTheory GlobalTheory.SignsAtTypePrimes
variable {D : D7}
namespace GlobalTheory.SignsAtTypePrimes
theorem _root_.solution (ψ : AddChar (AF D.host.F) ℂ) (hψ : IsStdChar D ψ (-1)) (k : Fin 2) {PP : Pl D.host.E}
    (res : kP PP ≃+* ZMod (D.host.g k)) (χ : AddChar (kP PP) D.what₂.LL)
    (hχ : ∀ c, D.what₂.embLL (χ c) = psiTxt D res c) (hχ1 : χ ≠ 1) {e : AE D}
    (he : Formalism.L2.NTheta.IsIdemAt e PP) (c : kP PP) :
    D.what₂.embLL (χ c) = Formalism.IndefR.Mi.psiAt ψ e
      (((Ideal.absNorm PP.asIdeal : ℕ) : D.host.E)⁻¹ * ((Formalism.IndefR.Mi.liftRes PP c : 𝓞 D.host.E) : D.host.E)) := by
  classical
  obtain ⟨t, ht⟩ := GlobalTheory.Mem.TypePrimes.Red.exists_hostXi0_inverse_integer D.host
  have hN : Ideal.absNorm PP.asIdeal = D.host.g k := absNorm_eq_of_res D res
  have hgp := D.host.g_prime k
  have hE0 : ∀ s r : 𝓞 D.host.E, (s : D.host.E) * D.host.xi0 = (r : D.host.E) → s = r * t := fun s r h => by
    apply Subtype.ext
    show (s : D.host.E) = (r : D.host.E) * (t : D.host.E)
    rw [← h, mul_assoc, ht, mul_one]

  have htP : t ∉ PP.asIdeal := by
    intro htP
    apply hχ1
    ext c'
    have hx : xiBar D PP = 0 := by
      unfold xiBar Formalism.L2.Col.redP
      rw [dif_neg]
      rintro ⟨_, r, s, hs, hsa, _⟩
      apply hs
      rw [hE0 s r hsa]
      exact Ideal.mul_mem_left _ _ htP
    have h1 := hχ c'
    rw [psiTxt_apply, hx, zero_mul, map_zero, AddChar.map_zero_eq_one, ← map_one D.what₂.embLL] at h1
    rw [AddChar.one_apply]
    exact D.what₂.embLL.injective h1
  haveI : PP.asIdeal.IsMaximal := PP.isMaximal
  obtain ⟨c0, hc0⟩ := Ideal.Quotient.exists_inv (I := PP.asIdeal) (a := Ideal.Quotient.mk PP.asIdeal t)
    (by rwa [Ne, Ideal.Quotient.eq_zero_iff_mem])
  have hxi : xiBar D PP = c0 :=
    Formalism.L2.Col.redP_eq PP (r := 1) (s := t) htP (by rw [map_one, mul_comm]; exact ht) (by rw [map_one]; exact hc0)

  set b : ℤ := (((res (xiBar D PP * c)).val : ℕ) : ℤ) with hbdef
  have hb : xiBar D PP * c = (b : kP PP) := by
    apply res.injective
    rw [map_intCast, hbdef, Int.cast_natCast, ZMod.natCast_zmod_val]

  rw [hχ c, psiTxt_apply, hb, map_intCast, ZMod.stdAddChar_coe]

  obtain ⟨v, hv⟩ := (GlobalTheory.IdemModTwo.isSplitIdem_iff e).1 he.1
  have hπ := GlobalTheory.SplitChart.chart_comp hv
  set π := GlobalTheory.SplitChart.comp hv with hπdef
  unfold Formalism.IndefR.Mi.psiAt
  rw [GlobalTheory.ThetaSupport.char_trace ψ hv, ← hπdef]
  set f : D.host.E →+* Fv D.host.F v := π.comp (incA D) with hf
  set L : 𝓞 D.host.E := Formalism.IndefR.Mi.liftRes PP c with hL
  have hLc : Ideal.Quotient.mk PP.asIdeal L = c := Function.surjInv_eq Ideal.Quotient.mk_surjective c

  have hgPP : ((D.host.g k : ℕ) : 𝓞 D.host.E) ∈ PP.asIdeal := by
    have := Ideal.absNorm_mem PP.asIdeal
    rwa [hN] at this
  have hfg : f ((D.host.g k : ℕ) : D.host.E) = algebraMap D.host.F (Fv D.host.F v) ((D.host.g k : 𝓞 D.host.F) : D.host.F) := by
    rw [map_natCast]; simp
  have hgv1 : Valued.v (f ((D.host.g k : ℕ) : D.host.E)) < 1 := by
    have := GlobalTheory.ThetaSupport.val_lt_one_of_mem he hπ hgPP
    simpa using this
  have hgv : ((D.host.g k : ℕ) : 𝓞 D.host.F) ∈ v.asIdeal := by
    rw [hfg, Examples₂.adicCompl_val_algebraMap] at hgv1
    exact (HeightOneSpectrum.valuation_lt_one_iff_mem (K := D.host.F) v _).1 hgv1
  obtain ⟨hNv, hsq⟩ := GlobalTheory.Mem.TypePrimes.Red.absNorm_and_unram (F := D.host.F) (E := D.host.E) hgp (D.nd.g_split k) v hgv

  have hgFv : ((D.host.g k : ℕ) : Fv D.host.F v) = algebraMap D.host.F (Fv D.host.F v) ((D.host.g k : 𝓞 D.host.F) : D.host.F) := by
    simp
  have hgne : ((D.host.g k : ℕ) : Fv D.host.F v) ≠ 0 := by
    rw [hgFv]
    exact (map_ne_zero _).2 (by exact_mod_cast hgp.ne_zero)
  have hgval : WithZero.exp (-1 : ℤ) ≤ Valued.v ((D.host.g k : ℕ) : Fv D.host.F v) := by
    rw [hgFv, Examples₂.adicCompl_val_algebraMap, HeightOneSpectrum.valuation_of_algebraMap]
    have hlow : ¬ v.intValuation ((D.host.g k : ℕ) : 𝓞 D.host.F) ≤ WithZero.exp (-((2 : ℕ) : ℤ)) :=
      fun h => hsq ((HeightOneSpectrum.intValuation_le_pow_iff_mem v _ 2).1 h)
    have hne : v.intValuation ((D.host.g k : ℕ) : 𝓞 D.host.F) ≠ 0 :=
      HeightOneSpectrum.intValuation_ne_zero v _ (by exact_mod_cast hgp.ne_zero)
    rw [← WithZero.exp_log hne] at hlow ⊢
    rw [WithZero.exp_le_exp] at hlow ⊢
    push_cast at hlow
    omega

  have ht0 : t ≠ 0 := fun h => by rw [h] at ht; simp at ht
  have hxit : D.host.xi0 = (t : D.host.E)⁻¹ := eq_inv_of_mul_eq_one_left ht
  have hξ : Valued.v (f D.host.xi0) ≤ 1 := by
    have h1 : Formalism.L2.Theta.finPart D (e * incA D ((t : D.host.E)⁻¹)) ∈ intAE D := by
      by_contra hc
      exact htP ((he.2 t ht0).2 hc)
    have h2 := GlobalTheory.SplitHecke.isInt_Ov.1 ((hπ.2.2.2 _).1 h1)
    rw [← hxit] at h2
    exact (HeightOneSpectrum.mem_adicCompletionIntegers _ _ v).1 h2

  have hy : L - (b : 𝓞 D.host.E) * t ∈ PP.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hLc, map_intCast, ← hb, hxi]
    linear_combination (-c) * hc0
  have hft : f D.host.xi0 * f (t : D.host.E) = 1 := by rw [← map_mul, ht, map_one]
  have hXv : Valued.v (f D.host.xi0 * f (L : D.host.E) - (b : Fv D.host.F v)) < 1 := by
    have h1 := GlobalTheory.ThetaSupport.val_lt_one_of_mem he hπ hy
    have e1 : f D.host.xi0 * f (L : D.host.E) - (b : Fv D.host.F v) =
        f D.host.xi0 * π (incA D ((L - (b : 𝓞 D.host.E) * t : 𝓞 D.host.E) : D.host.E)) := by
      change _ = f D.host.xi0 * f ((L - (b : 𝓞 D.host.E) * t : 𝓞 D.host.E) : D.host.E)
      have hb' : f (((b : 𝓞 D.host.E)) : D.host.E) = (b : Fv D.host.F v) := by
        rw [show (((b : 𝓞 D.host.E)) : D.host.E) = (b : D.host.E) from map_intCast (algebraMap (𝓞 D.host.E) D.host.E) b,
          map_intCast]
      push_cast
      rw [map_sub, map_mul, hb']
      linear_combination (b : Fv D.host.F v) * hft
    rw [e1, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' hξ) h1
  have hint : (f D.host.xi0 * f (L : D.host.E) - (b : Fv D.host.F v)) / ((D.host.g k : ℕ) : Fv D.host.F v) ∈
      v.adicCompletionIntegers D.host.F := by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers, map_div₀]
    have hpos : 0 < Valued.v ((D.host.g k : ℕ) : Fv D.host.F v) := lt_of_lt_of_le (by simp) hgval
    rw [div_le_one₀ hpos]
    exact (val_le_of_lt_one _ hXv).trans hgval
  have hsplit : π (incA D (D.host.xi0 * (((Ideal.absNorm PP.asIdeal : ℕ) : D.host.E)⁻¹ * (L : D.host.E)))) =
      algebraMap D.host.F (Fv D.host.F v) ((b : D.host.F) / ((D.host.g k : ℕ) : D.host.F)) +
        (f D.host.xi0 * f (L : D.host.E) - (b : Fv D.host.F v)) / ((D.host.g k : ℕ) : Fv D.host.F v) := by
    change f (D.host.xi0 * (((Ideal.absNorm PP.asIdeal : ℕ) : D.host.E)⁻¹ * (L : D.host.E))) = _
    rw [hN, map_mul, map_mul, map_inv₀, map_natCast, map_div₀, map_intCast, map_natCast]
    field_simp
    ring
  rw [hsplit, GlobalTheory.ThetaSupport.psiV_add ψ hv, psiV_alg ψ hψ _ hgp v hNv hsq b, psiV_int ψ hψ v _ hint, mul_one]
end GlobalTheory.SignsAtTypePrimes
