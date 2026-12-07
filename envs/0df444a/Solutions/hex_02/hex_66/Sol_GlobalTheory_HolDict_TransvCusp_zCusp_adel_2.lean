-- Prove2me | solution 2 for GlobalTheory.HolDict.TransvCusp.zCusp_adel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:56:12.536487+00:00
-- url     : https://prove2.me/submissions/1c0cccbe-32b5-402f-b7dc-b32043638f82

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_79.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchimedeanLiftUnitaryGroupProduct
import Definitions.hex_6e.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDomainFramesEqGramFramesUnitary
import Definitions.hex_e0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicAdelicFormOfBoundedSectionStatement
import Definitions.hex_0b.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicTransvectionSubgroupEqAdelesClosed
import Definitions.hex_6e.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransvectionSubgroupCocompactHaarFundamentalDomaStatement
import Definitions.hex_b2.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryTopology
import Definitions.hex_ad.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_PeriodLatticeCountable
import Definitions.hex_cf.hex_95.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_LatticeSpanMembership
import Definitions.hex_3c.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicCuspFormTransvectionConstantTermsZero
import Theorems.hex_89.hex_02.Thm_GlobalTheory_HolDict_TransvCusp_setIntegral_eq_zero_of_means
import Theorems.hex_1b.hex_17.Thm_GlobalTheory_HolDict_TransvCusp_mul_transv
import Theorems.hex_da.hex_02.Thm_GlobalTheory_HolDict_TransvCusp_flowMat_eq_transv
import Theorems.hex_eb.hex_21.Thm_GlobalTheory_HolDict_TransvCusp_exists_mean_zero
import Theorems.hex_d1.hex_f5.Thm_GlobalTheory_HolDict_TransvCusp_archM_mul
import Theorems.hex_70.hex_6b.Thm_GlobalTheory_HolDict_TransvCusp_exists_rat
import Theorems.hex_5c.hex_81.Thm_GlobalTheory_HolDict_TransvCusp_exists_isIso
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_94.hex_8f.Thm_Formalism_IndefR_FWT_IsModelBaseFrameFamily_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_3b.hex_6f.Thm_Formalism_L2_Pj_adel_muPin
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c2.hex_9b.Thm_GlobalTheory_HolDict_BackHol_archM_mul
import Theorems.hex_1a.hex_83.Thm_GlobalTheory_HolDict_FdDom_dom_iff_frDoms
import Theorems.hex_7e.hex_d7.Thm_GlobalTheory_HolDict_ModelRep_conj_mem
import Theorems.hex_84.hex_7a.Thm_GlobalTheory_HolDict_TransvGroup_transvection_group
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_31.hex_3e.Thm_GlobalTheory_Mem_AdelicGroupTop_adelic_unitary_topology
import Theorems.hex_9f.hex_f1.Thm_GlobalTheory_PointAtPlace_archM_mul
import Theorems.hex_d1.hex_5b.Thm_GlobalTheory_RealLift_exists_real_lift
import Theorems.hex_ae.hex_2d.Thm_GlobalTheory_T_holomorphicAdelicForm_of_boundedSection
import Theorems.hex_37.hex_14.Thm_GlobalTheory_T_transvectionSubgroup_cocompact_haar_fundamentalDomain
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
import Theorems.hex_bb.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_EmbeddingHermitianPairs_det_flowMat
import Theorems.hex_1e.hex_c8.Thm_ReciprocityTheory_ChartRestriction_G_FD_EmbeddingHermitianPairs_flowMat_mul
import Theorems.hex_96.hex_14.Thm_ReciprocityTheory_ChartRestriction_G_FD_EmbeddingHermitianPairs_flow_flow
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
import Theorems.hex_1d.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_FD_TransvectionPeriodicity_flow_real_mem_dom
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
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu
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
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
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
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HolDict GlobalTheory.HolDict.TransvCusp
open ReciprocityTheory.ChartRestriction.G.FD
namespace GlobalTheory.HolDict.TransvCusp
theorem _root_.solution : ∀ (D : D7) (θ : InfFam D) (V : HSp D) (S : D.what₂.Tau → SPar) (M : DSModel V S) (w : D.what₂.Tau → Fin V.rank → ℤ) (r : ℕ) (hr : V.rank = r) (Comp : Type) (X : Comp → ReciprocityTheory.ChartRestriction.G.FD.Data D.host.E r) (la : ∀ k, ReciprocityTheory.ChartRestriction.G.FD.Wt (X k).Ψ r) (dict : GA D V → Σ k, ReciprocityTheory.ChartRestriction.G.FD.Frame (X k).Ψ r) (mu : GA D V → ℂ) (c : Comp → ℂ) (Kf : Subgroup (GA D V)), HolShape M → GoodDict θ M w hr X la dict mu c Kf → ∀ P : FDSec X, IsHolCusp X la P → ZCusp V (adel V dict (muPin V dict mu c) P) := by
  intro D θ V S M w r hr Comp X la dict mu c Kf hM hG P hP ξ hξ μ 𝓕 hμ h𝓕 g
  subst hr
  have hθ := hG.inf
  obtain ⟨⟨hleft, ⟨U, hU, hlev⟩, hcont⟩, ⟨C, hC⟩, -, -⟩ :=
    GlobalTheory.T.holomorphicAdelicForm_of_boundedSection D θ V S M w _ rfl Comp X la dict mu c Kf hM hG P fun k => (hP k).1
  set φ := adel V dict (muPin V dict mu c) P with hφ
  obtain ⟨-, -, -, hB, hT, -, hQ⟩ := GlobalTheory.Mem.AdelicGroupTop.adelic_unitary_topology D V
  obtain ⟨L, hL1, -, hLc, hLU, hLL, -, -, -, hH⟩ := GlobalTheory.RealLift.exists_real_lift D θ V hθ
  obtain ⟨⟨eZ, -⟩, -, hZ1, hZ2, -⟩ := GlobalTheory.HolDict.TransvGroup.transvection_group D θ V hθ ξ hξ
  obtain ⟨-, hfin, hdec⟩ := GlobalTheory.T.transvectionSubgroup_cocompact_haar_fundamentalDomain D θ V hθ ξ hξ
  obtain ⟨e, he, -, -⟩ := FdDom.dom_iff_frDoms D θ V S M w _ rfl Comp X la dict mu c Kf hM hG (dict g).1
  have hcomm : ∀ a b : ZI V ξ, a * b = b * a := fun a b => by
    obtain ⟨a, rfl⟩ := eZ.surjective a
    obtain ⟨b, rfl⟩ := eZ.surjective b
    rw [← map_mul, ← map_mul, mul_comm]
  obtain ⟨γ, hγ, hfr, hbase⟩ := hG.base.2.2 g
  obtain ⟨m, hm, hγm⟩ := exists_rat hθ hγ
  have hGm : (X (dict g).1).Gm = -V.gramᵀ := (hG.model _).1
  obtain ⟨N, hN, hiso⟩ := exists_isIso (X (dict g).1) hGm hξ hm
  set ξ' := (N : D.host.E) • (m.1 *ᵥ ξ) with hξ'
  obtain ⟨th, -, -, -, -, hdom, -⟩ := hG.unif
  obtain ⟨B, hB0, hBt, hmean⟩ := exists_mean_zero (X (dict g).1) (la _) (hP _) hiso

  let T : D.what₂.Tau → ℝ → Mt V.rank := fun ρ t =>
    1 + ((t : ℂ) * Complex.I) • vecMulVec (fun i => tauE D ρ (ξ i)) (star (fun i => tauE D ρ (ξ i)) ᵥ* gramAt D V ρ)
  let κ : D.what₂.Tau → ℝ := fun ρ => (X (dict g).1).c (e ρ) * N ^ 2
  have hκ : ∀ ρ, κ ρ ≠ 0 := fun ρ => by
    have h1 : (e ρ).1 (X (dict g).1).ξ0 ≠ 0 := (map_ne_zero _).2 (X (dict g).1).ξ0_ne
    have h2 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
    simp only [κ, Data.c]
    positivity
  have hAT : ∀ ρ (s : ℝ), archM V (θ ρ) γ * T ρ (κ ρ * s) = (X (dict g).1).flowMat ξ' (e ρ) s * archM V (θ ρ) γ := by
    intro ρ s
    rw [mul_transv (hLU γ ρ), flowMat_eq_transv _ hGm ξ' (e ρ) s N (archM V (θ ρ) γ *ᵥ fun i => tauE D ρ (ξ i)), he]
    · simp only [κ, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast]
      rfl
    · intro i
      rw [he, hγm, hξ', Pi.smul_apply, smul_eq_mul, map_mul, map_natCast, RingHom.map_mulVec]
      rfl
  have hAdet : ∀ ρ, (archM V (θ ρ) γ).det ≠ 0 := fun ρ h0 => by
    have h1 : (archM V (θ ρ) γ)ᴴ * gramAt D V ρ * archM V (θ ρ) γ = gramAt D V ρ := hLU γ ρ
    have h2 := congrArg Matrix.det h1
    rw [Matrix.det_mul, h0, mul_zero] at h2
    exact (hH ρ).2 h2.symm

  have hval : ∀ v ∈ GinfC V, ∀ s : (X (dict g).1).Ψ → ℝ,
      (∀ ρ, archM V (θ ρ) γ * archM V (θ ρ) v = (X (dict g).1).flowMat ξ' (e ρ) (s (e ρ)) * archM V (θ ρ) γ) →
      φ (v * g) = c (dict g).1 * mu g * P (dict g).1 ((X (dict g).1).flow ξ' (fun τ => (s τ : ℂ)) (dict g).2) := by
    intro v hv s hs
    have hv' : g⁻¹ * v * g ∈ GinfC V := (MonoidHom.normal_ker (finHom V)).conj_mem' v hv g
    obtain ⟨γ', hγ', x, hx, hxm⟩ := hbase _ hv'
    have e1 : g * (g⁻¹ * v * g) = v * g := by group
    have e2 : γ * g * (g⁻¹ * v * g) = γ * v * g := by group
    rw [e1] at hx
    rw [e2] at hxm
    have hxf : x = (X (dict g).1).flow ξ' (fun τ => (s τ : ℂ)) (dict g).2 := by
      funext τ
      obtain ⟨ρ, rfl⟩ := e.surjective τ
      have h1 : mat x (e ρ) = archM V (θ ρ) (γ * v * g) * x0Mat M ρ := hxm ρ _ (he ρ)
      have h2 : mat (dict g).2 (e ρ) = archM V (θ ρ) (γ * g) * x0Mat M ρ := hfr ρ _ (he ρ)
      change mat x (e ρ) = _ * mat (dict g).2 (e ρ)
      rw [h1, h2, archM_mul, archM_mul, archM_mul, hs]
      simp only [Matrix.mul_assoc]
    have hmu : mu v = 1 := by
      obtain ⟨ee, hee, -⟩ := hG.wt
      rw [hee v hv]
      refine Finset.prod_eq_one fun ρ _ => ?_
      have h1 := congrArg Matrix.det (hs ρ)
      rw [Matrix.det_mul, Matrix.det_mul, EmbeddingHermitianPairs.det_flowMat _ hiso.2.1, mul_comm] at h1
      rw [mul_right_cancel₀ (hAdet ρ) h1, _root_.one_zpow]
    have hxd : x ∈ (X (dict g).1).dom := hxf ▸ TransvectionPeriodicity.flow_real_mem_dom _ hiso.2.1 s _ (hdom g)
    rw [hφ, adel_muPin, hx, hG.muUnit.1, hmu, one_mul]
    change _ * P (dict g).1 (lact γ' x) = _
    rw [(hP _).1.1.2.2 γ' hγ' x hxd, hG.chi _ γ' hγ', one_mul, hxf]

  let tv : ((X (dict g).1).Ψ → ℝ) → D.what₂.Tau → Mt V.rank := fun s ρ => T ρ (κ ρ * s (e ρ))
  have htv : ∀ s, tv s ∈ UG (gramAt D V) ∧ L (tv s) ∈ ZI V ξ := fun s => by
    obtain ⟨z, hz, hz', hzm⟩ := hZ2 (tv s) fun ρ => ⟨_, rfl⟩
    have : tv s = fun τ => archM V (θ τ) z := funext fun τ => (hzm τ).symm
    rw [this, hLL z hz']
    exact ⟨hLU z, hz⟩
  have htc : Continuous tv := by
    refine continuous_pi fun ρ => ?_
    simp only [tv, T]
    fun_prop
  let u : ((X (dict g).1).Ψ → ℝ) → ZI V ξ := fun s => ⟨L (tv s), (htv s).2⟩
  have hu : Continuous u := (hLc.comp_continuous htc fun s => (htv s).1).subtype_mk _
  have : Countable ((GQ V).subgroupOf (ZI V ξ)) :=
    Function.Injective.countable (f := fun a => (⟨a.1.1, a.2⟩ : GQ V)) fun a b h =>
      Subtype.ext (Subtype.ext (congrArg (fun y : GQ V => (y : GA D V)) h))
  refine setIntegral_eq_zero_of_means hcomm _ μ 𝓕 h𝓕 (hfin μ 𝓕 hμ h𝓕).2 (fun z => φ ((z : GA D V) * g))
    (hcont.comp (continuous_subtype_val.mul continuous_const)) C (fun z => hC _) (fun a ha z => ?_) u hu B hB0 hBt fun z => ?_
  · change φ ((a : GA D V) * z * g) = _
    rw [mul_assoc]
    exact hleft _ ha _
  · obtain ⟨γ₁, hγ₁, hγ₁', v, hv, hv', k, -, hk, hkU, ez⟩ :=
      hdec (U.comap (MulAut.conj g⁻¹).toMonoidHom) (hU.preimage (by
        change Continuous fun k : GA D V => g⁻¹ * k * g⁻¹⁻¹
        fun_prop)) z z.2
    choose t ht using hZ1 v hv
    let s₀ : (X (dict g).1).Ψ → ℝ := fun τ => t (e.symm τ) / κ (e.symm τ)
    have key : ∀ s, φ (((u s * z : ZI V ξ) : GA D V) * g) = c (dict g).1 * mu g *
        P (dict g).1 ((X (dict g).1).flow ξ' (fun τ => (s τ : ℂ))
          ((X (dict g).1).flow ξ' (fun τ => (s₀ τ : ℂ)) (dict g).2)) := fun s => by
      have h1 : L (tv s) * γ₁ = γ₁ * L (tv s) := congrArg Subtype.val (hcomm (u s) ⟨γ₁, hγ₁⟩)
      have h2 : ((u s * z : ZI V ξ) : GA D V) * g = γ₁ * (L (tv s) * v * g * (g⁻¹ * k * g⁻¹⁻¹)) := by
        change L (tv s) * z * g = _
        rw [ez, ← mul_assoc, ← mul_assoc, h1]
        group
      have hk' : g⁻¹ * k * g⁻¹⁻¹ ∈ GfC V := (MonoidHom.normal_ker (infHom V)).conj_mem k hk g⁻¹
      rw [h2, hleft _ hγ₁', hlev (g⁻¹ * k * g⁻¹⁻¹) hkU hk', hval _ (mul_mem (hL1 _ (htv s).1).1 hv') (s + s₀),
        EmbeddingHermitianPairs.flow_flow _ hiso.2.1]
      · congr 3
        funext τ
        simp
      · intro ρ
        have h3 : archM V (θ ρ) v = T ρ (κ ρ * s₀ (e ρ)) := by
          rw [ht ρ]
          simp only [s₀, Equiv.symm_apply_apply, mul_div_cancel₀ _ (hκ ρ)]
          rfl
        rw [archM_mul, (hL1 _ (htv s).1).2, h3, ← Matrix.mul_assoc, hAT, Matrix.mul_assoc, hAT, ← Matrix.mul_assoc,
          EmbeddingHermitianPairs.flowMat_mul _ hiso.2.1, Pi.add_apply, Complex.ofReal_add]
    simp only [key]
    rw [integral_const_mul]
    exact mul_eq_zero_of_right _ (hmean _ (TransvectionPeriodicity.flow_real_mem_dom _ hiso.2.1 s₀ _ (hdom g)))
end GlobalTheory.HolDict.TransvCusp
