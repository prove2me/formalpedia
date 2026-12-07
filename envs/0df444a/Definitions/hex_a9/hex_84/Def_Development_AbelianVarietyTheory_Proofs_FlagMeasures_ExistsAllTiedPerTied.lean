-- Prove2me | Definitions.hex_a9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAllTiedPerTied
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAllTiedPerTied
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T12:12:39.326319+00:00
-- url     : https://prove2.me/theorems/a9849366-b6dd-50ea-9948-3f520c8a5317
-- title:
--   Exists All Tied Per Tied
-- statement:
--   Definitions and structural lemmas for Exists All Tied Per Tied, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsAllTiedPerTied.lean

import Mathlib
import Definitions.hex_b3.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsBesPosOfBesselTied
import Definitions.hex_cb.hex_47.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ThetaKernelInvarianceStatement
import Definitions.hex_39.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AnisotropicIteratedIntegrabilityStatement
import Definitions.hex_e5.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AnisotropicIteratedIntegrability
import Definitions.hex_99.hex_be.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ThetaUnipotentConjugation
import Definitions.hex_51.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ThetaUnipotentActionCocycle
import Definitions.hex_7a.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueNormalizedHaarMeasureAdelicUnitary
import Definitions.hex_c7.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BesselCharacterGenericCharacterLaws
import Definitions.hex_bc.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsClosedNFlag
import Definitions.hex_ca.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryUnimodularExistsFundamentalDomain
import Definitions.hex_37.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitOfCocompact
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_89.hex_a6.Thm_Formalism_IndefR_Lift_IsAdjOf_unique
import Theorems.hex_20.hex_f5.Thm_Formalism_IndefR_Lift_IsBu_unique
import Theorems.hex_f3.hex_37.Thm_Formalism_IndefR_Lift_IsIo_unique
import Theorems.hex_67.hex_a5.Thm_Formalism_IndefR_Lift_IsKap_unique
import Theorems.hex_2c.hex_cd.Thm_Formalism_IndefR_Lift_IsLamP_unique
import Theorems.hex_f3.hex_0f.Thm_Formalism_IndefR_Lift_IsThetaP_unique
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e6.hex_a8.Thm_GlobalTheory_BesselChar_Unip_conj
import Theorems.hex_91.hex_a0.Thm_GlobalTheory_BesselChar_Unip_mul
import Theorems.hex_21.hex_c6.Thm_GlobalTheory_BesselChar_besChar_conj
import Theorems.hex_1e.hex_87.Thm_GlobalTheory_BesselChar_besChar_continuous
import Theorems.hex_58.hex_91.Thm_GlobalTheory_BesselChar_besChar_mul
import Theorems.hex_0c.hex_ff.Thm_GlobalTheory_BesselChar_besChar_rat
import Theorems.hex_dd.hex_34.Thm_GlobalTheory_BesselConvDefinite_measure_fundamentalDomain_lt_top
import Theorems.hex_45.hex_7c.Thm_GlobalTheory_Dec_IsFdegG_unique
import Theorems.hex_cf.hex_0b.Thm_GlobalTheory_Dec_IsOpOf_unique
import Theorems.hex_6f.hex_00.Thm_GlobalTheory_DefiniteQuotient_exists_compact
import Theorems.hex_37.hex_a6.Thm_GlobalTheory_HeisCoord_chr_rat
import Theorems.hex_81.hex_34.Thm_GlobalTheory_HeisCoord_conj_mem
import Theorems.hex_ed.hex_3e.Thm_GlobalTheory_HeisCoord_coords_laws
import Theorems.hex_54.hex_66.Thm_GlobalTheory_HeisLaw_chr_mul
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_87.hex_89.Thm_GlobalTheory_IdemModTwo_SplitAt_conj
import Theorems.hex_b7.hex_4c.Thm_GlobalTheory_IdemModTwo_SplitAt_unique
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_31.hex_3e.Thm_GlobalTheory_Mem_AdelicGroupTop_adelic_unitary_topology
import Theorems.hex_8e.hex_98.Thm_GlobalTheory_Mem_AnisoQuotient_exists_compact
import Theorems.hex_66.hex_f3.Thm_GlobalTheory_Mem_TrueRecord_integral_aut
import Theorems.hex_f5.hex_da.Thm_GlobalTheory_Mem_TrueRecord_integral_unit
import Theorems.hex_1d.hex_f3.Thm_GlobalTheory_Mem_UnipCocompact_radicals_cocompact
import Theorems.hex_da.hex_6a.Thm_GlobalTheory_Mem_UnitaryEmb_exists_embHom
import Theorems.hex_5d.hex_34.Thm_GlobalTheory_Mem_VolMeasure_existsUnique_isVolMeasG
import Theorems.hex_28.hex_07.Thm_GlobalTheory_Per_FJConv_iterated_integrableOn
import Theorems.hex_7e.hex_9b.Thm_GlobalTheory_Per_FJDat_even_codim
import Theorems.hex_9f.hex_7e.Thm_GlobalTheory_Per_FJDat_isIsoSub
import Theorems.hex_28.hex_6d.Thm_GlobalTheory_Per_isAniso_Xs
import Theorems.hex_37.hex_cc.Thm_GlobalTheory_Per_one_lt_rank_Xs
import Theorems.hex_a4.hex_37.Thm_GlobalTheory_RootExch_CoefInt_exists_compact
import Theorems.hex_86.hex_bc.Thm_GlobalTheory_T_theta_convolution_anisotropic
import Theorems.hex_b4.hex_e3.Thm_GlobalTheory_T_theta_kernel_invariance
import Theorems.hex_3f.hex_a8.Thm_GlobalTheory_UpqTopology_left_inv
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
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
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
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj
import Theorems.hex_73.hex_92.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_integrable
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField
open scoped TensorProduct
namespace GlobalTheory.Per.Inhab
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Iterated
variable {G N : Type} [MeasurableSpace G] [MeasurableSpace N] {μ : Measure G} {𝓕 : Set G} {ν : Measure N} {𝓝 : Set N}
  {P P' R : G → N → ℂ}
theorem iterated_add (h : (∀ g, IntegrableOn (P g) 𝓝 ν) ∧ IntegrableOn (fun g => ∫ n in 𝓝, P g n ∂ν) 𝓕 μ)
    (h' : (∀ g, IntegrableOn (P' g) 𝓝 ν) ∧ IntegrableOn (fun g => ∫ n in 𝓝, P' g n ∂ν) 𝓕 μ)
    (hR : ∀ g n, R g n = P g n + P' g n) :
    ∫ g in 𝓕, ∫ n in 𝓝, R g n ∂ν ∂μ = ∫ g in 𝓕, ∫ n in 𝓝, P g n ∂ν ∂μ + ∫ g in 𝓕, ∫ n in 𝓝, P' g n ∂ν ∂μ := by
  rw [← integral_add h.2 h'.2]
  congr 1
  funext g
  rw [← integral_add (h.1 g) (h'.1 g)]
  simp only [hR]
theorem iterated_mul (c : ℂ) (hR : ∀ g n, R g n = c * P g n) :
    ∫ g in 𝓕, ∫ n in 𝓝, R g n ∂ν ∂μ = c * ∫ g in 𝓕, ∫ n in 𝓝, P g n ∂ν ∂μ := by
  simp only [hR, integral_const_mul]
end Iterated
variable {D : D7}
theorem flag_topology (B : HSp D) {ρ : ℕ} {e : Matrix (Fin B.rank) (Fin ρ) D.host.E} (he : IsIsoSub B e) :
    LocallyCompactSpace (NFlag B e) ∧ SecondCountableTopology (NFlag B e) ∧ BorelSpace (NFlag B e) ∧
      Countable (NFlagQ B e) := by
  obtain ⟨i1, i2, i3, i4, i5, i6, i7⟩ := GlobalTheory.Mem.AdelicGroupTop.adelic_unitary_topology D B
  obtain ⟨K, hK, h⟩ := (GlobalTheory.Mem.UnipCocompact.radicals_cocompact D B ρ e he).1
  haveI : DiscreteTopology (GQ B ⊓ NFlag B e : Subgroup (GA D B)) :=
    DiscreteTopology.of_subset (s := (GQ B : Set (GA D B))) i6 (fun x hx => hx.1)
  have h1 : IsClosed ((GQ B ⊓ NFlag B e : Subgroup (GA D B)) : Set (GA D B)) := Subgroup.isClosed_of_discrete
  have h2 : IsClosed (NFlag B e : Set (GA D B)) := by
    convert h1.mul_right_of_isCompact (hK.image continuous_subtype_val) using 1
    ext x
    constructor
    · intro hx
      obtain ⟨γ, hγ, k, hk, e⟩ := h ⟨x, hx⟩
      exact ⟨γ, ⟨hγ, γ.2⟩, k, ⟨k, hk, rfl⟩, (congrArg Subtype.val e).symm⟩
    · rintro ⟨γ, hγ, _, ⟨k, -, rfl⟩, rfl⟩
      exact mul_mem hγ.2 k.2
  refine ⟨h2.locallyCompactSpace,
    (inferInstance : SecondCountableTopology (NFlag B e : Set (GA D B))), inferInstance, ?_⟩
  exact Function.Injective.countable (f := fun γ : NFlagQ B e => (⟨γ.1.1, γ.2⟩ : GQ B))
    fun a b h => Subtype.ext (Subtype.ext (congrArg (fun x : GQ B => (x : GA D B)) h))
section Invariant
variable {A B : HSp D} {ι : A.V →ₗ[D.host.E] B.V} {ρ : ℕ} {e : Matrix (Fin B.rank) (Fin ρ) D.host.E}
structure IsRatInv (ι : A.V →ₗ[D.host.E] B.V) (e : Matrix (Fin B.rank) (Fin ρ) D.host.E)
    (Q : GA D A → GA D B → ℂ) : Prop where
  norm : ∀ δ γ, EmbRel B A ι δ γ → ∀ n ∈ NFlag B e, δ * n * δ⁻¹ ∈ NFlag B e
  left : ∀ g, ∀ n ∈ NFlag B e, ∀ γ ∈ NFlag B e, γ ∈ GQ B → Q g (γ * n) = Q g n
  conj : ∀ g, ∀ n ∈ NFlag B e, ∀ γ ∈ GQ A, ∀ δ, EmbRel B A ι δ γ → Q (γ * g) (δ * n * δ⁻¹) = Q g n
variable {Q : GA D A → GA D B → ℂ}
theorem IsRatInv.integral_eq (hQ : IsRatInv ι e Q) (he : IsIsoSub B e) (hι : HSpace.IsIsomEmb A B ι) (hA : A.SigOK)
    {μ 𝓕 μ' 𝓕'} (hv : IsVolPair D A μ 𝓕) (hv' : IsVolPair D A μ' 𝓕') {ν 𝓝 ν' 𝓝'} (hN : IsUnitN B e ν 𝓝)
    (hN' : IsUnitN B e ν' 𝓝') :
    ∫ g in 𝓕, ∫ n in 𝓝, Q g n ∂ν ∂μ = ∫ g in 𝓕', ∫ n in 𝓝', Q g n ∂ν' ∂μ' := by
  obtain ⟨_, _, _, _, _, -, _⟩ := GlobalTheory.Mem.AdelicGroupTop.adelic_unitary_topology D A
  obtain ⟨-, -, -, -, _, -, -⟩ := GlobalTheory.Mem.AdelicGroupTop.adelic_unitary_topology D B
  obtain ⟨_, _, _, _⟩ := flag_topology B he
  obtain ⟨s, -, hs, hq⟩ := GlobalTheory.Mem.UnitaryEmb.exists_embHom D B A ι hι
  have hl : ∀ g, ∀ γ ∈ NFlagQ B e, ∀ n : NFlag B e, Q g (γ * n : NFlag B e) = Q g n :=
    fun g γ hγ n => hQ.left g n n.2 γ γ.2 hγ
  have e1 : ∀ g, ∫ n in 𝓝', Q g n ∂ν' = ∫ n in 𝓝, Q g n ∂ν := fun g =>
    GlobalTheory.Mem.TrueRecord.integral_unit _ hN'.1 hN'.2.1 hN'.2.2 hN.1 hN.2.1 hN.2.2 _ (hl g)
  simp only [e1]
  obtain rfl : μ = μ' := (GlobalTheory.Mem.VolMeasure.existsUnique_isVolMeasG D A hA).unique hv.1 hv'.1
  haveI := hv.1.1
  refine hv.2.setIntegral_eq hv'.2 fun γ g => ?_
  have r1 : EmbRel B A ι (s γ) γ := (hs _ _).2 rfl
  have r2 : EmbRel B A ι (s γ)⁻¹ (γ : GA D A)⁻¹ := (hs _ _).2 (map_inv s _).symm
  let c : NFlag B e ≃ₜ* NFlag B e :=
    { toFun := fun n => ⟨s γ * n * (s γ)⁻¹, hQ.norm _ _ r1 n n.2⟩
      invFun := fun n => ⟨(s γ)⁻¹ * n * (s γ)⁻¹⁻¹, hQ.norm _ _ r2 n n.2⟩
      left_inv := fun n => Subtype.ext (by simp [mul_assoc])
      right_inv := fun n => Subtype.ext (by simp [mul_assoc])
      map_mul' := fun a b => Subtype.ext (by simp [mul_assoc])
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hc : ∀ n, c n ∈ NFlagQ B e ↔ n ∈ NFlagQ B e := fun n => by
    change s γ * (n : GA D B) * (s γ)⁻¹ ∈ GQ B ↔ (n : GA D B) ∈ GQ B
    rw [Subgroup.mul_mem_cancel_right _ (inv_mem (hq _ γ.2)), Subgroup.mul_mem_cancel_left _ (hq _ γ.2)]
  refine (GlobalTheory.Mem.TrueRecord.integral_aut _ hN.1 hN.2.1 hN.2.2 c hc _ (hl ((γ : GA D A) * g))).symm.trans ?_
  congr 1
  funext n
  exact hQ.conj g n n.2 γ γ.2 _ r1
theorem IsRatInv.integrable (hQ : IsRatInv ι e Q) (he : IsIsoSub B e) (hι : HSpace.IsIsomEmb A B ι) (hA : IsAniso A)
    (hc : Continuous fun q : GA D A × NFlag B e => Q q.1 q.2) {μ 𝓕} (hv : IsVolPair D A μ 𝓕) {ν 𝓝} (hN : IsUnitN B e ν 𝓝) :
    (∀ g, IntegrableOn (fun n : NFlag B e => Q g n) 𝓝 ν) ∧ IntegrableOn (fun g => ∫ n in 𝓝, Q g n ∂ν) 𝓕 μ := by
  obtain ⟨K, hK, hcov⟩ := GlobalTheory.Mem.AnisoQuotient.exists_compact D A hA
  obtain ⟨K', hK', hcov'⟩ := (GlobalTheory.Mem.UnipCocompact.radicals_cocompact D B _ _ he).1
  obtain ⟨s, -, hs, -⟩ := GlobalTheory.Mem.UnitaryEmb.exists_embHom D B A ι hι
  obtain ⟨_, _, _, _, _, _, _⟩ := GlobalTheory.Mem.AdelicGroupTop.adelic_unitary_topology D A
  obtain ⟨_, _, _, _, _, _, _⟩ := GlobalTheory.Mem.AdelicGroupTop.adelic_unitary_topology D B
  haveI := hv.1.1
  have hfin : μ 𝓕 < ⊤ := GlobalTheory.BesselConvDefinite.measure_fundamentalDomain_lt_top (GQ A) hK hcov μ hv.2
  obtain ⟨M, hM⟩ := (hK.prod hK').exists_bound_of_continuousOn hc.continuousOn
  refine FJConv.iterated_integrableOn hfin.ne (by rw [hN.2.2]; exact ENNReal.one_ne_top) hc (M := M) fun g n => ?_
  obtain ⟨γ, hγ, k, hk, rfl⟩ := hcov g
  obtain ⟨γ', hγ', k', hk', e⟩ := hcov' ⟨_, hQ.norm _ γ⁻¹ ((hs _ _).2 rfl) n n.2⟩
  have e' : s γ⁻¹ * n * (s γ⁻¹)⁻¹ = (γ' : GA D B) * k' := congrArg Subtype.val e
  have e1 : (n : GA D B) = s γ * (γ' * k') * (s γ)⁻¹ := by
    rw [← e']; simp only [map_inv, inv_inv, mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one]
  refine le_trans (le_of_eq ?_) (hM (k, k') ⟨hk, hk'⟩)
  rw [e1, hQ.conj k _ (mul_mem γ'.2 k'.2) γ hγ _ ((hs _ _).2 rfl), hQ.left k _ k'.2 _ γ'.2 hγ']
end Invariant
section Integrands
variable {A B : HSp D} {ι : A.V →ₗ[D.host.E] B.V} {s : GA D A → GA D B} {φ : GA D A → ℂ} {F : GA D B → ℂ}
theorem conj_arg (hι : HSpace.IsIsomEmb A B ι) (hs : ∀ h, EmbRel B A ι (s h) h) (hF : IsAutFun B F) {γ δ}
    (hγ : γ ∈ GQ A) (hδ : EmbRel B A ι δ γ) (g n y) : F (δ * n * δ⁻¹ * s (γ * g) * y) = F (n * s g * y) := by
  obtain ⟨s₀, -, hrel, hq⟩ := GlobalTheory.Mem.UnitaryEmb.exists_embHom D B A ι hι
  obtain rfl : s = s₀ := funext fun h => (hrel h _).1 (hs h)
  rw [(hrel _ _).1 hδ, ← hF.left _ (hq γ hγ) (n * s₀ g * y)]
  simp only [map_mul, mul_assoc, inv_mul_cancel_left]
theorem emb_continuous (hι : HSpace.IsIsomEmb A B ι) (hs : ∀ h, EmbRel B A ι (s h) h) : Continuous s := by
  obtain ⟨s₀, hc, hrel, -⟩ := GlobalTheory.Mem.UnitaryEmb.exists_embHom D B A ι hι
  obtain rfl : s = s₀ := funext fun h => (hrel h _).1 (hs h)
  exact hc
theorem emb_unique (hι : HSpace.IsIsomEmb A B ι) (hs : ∀ h, EmbRel B A ι (s h) h) {s' : GA D A → GA D B}
    (hs' : ∀ h, EmbRel B A ι (s' h) h) : s = s' := by
  obtain ⟨s₀, -, hrel, -⟩ := GlobalTheory.Mem.UnitaryEmb.exists_embHom D B A ι hι
  exact funext fun h => ((hrel h _).1 (hs h)).trans ((hrel h _).1 (hs' h)).symm
theorem bes_inv {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsStdChar D ψ (-1)) (hι : HSpace.IsIsomEmb A B ι) (d : BesDat A B ι)
    (hs : ∀ h, EmbRel B A ι (s h) h) (hφ : IsAutFun A φ) (hF : IsAutFun B F) :
    IsRatInv ι d.e fun h n => star (φ h) * F (n * s h * (d.y : GA D B)) * star (besChar ψ d n) where
  norm δ γ h n hn := (BesselChar.besChar_conj ψ d δ γ h n hn).1
  left g n hn γ hγ hq := by
    rw [BesselChar.besChar_mul ψ d γ n hγ hn, BesselChar.besChar_rat ψ hψ.1 d γ hγ hq, one_mul, mul_assoc γ, mul_assoc γ,
      hF.left γ hq]
  conj g n hn γ hγ δ hδ := by
    rw [(BesselChar.besChar_conj ψ d δ γ hδ n hn).2, conj_arg hι hs hF hγ hδ, hφ.left γ hγ]
theorem besConv {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsStdChar D ψ (-1)) (hι : HSpace.IsIsomEmb A B ι) (hA : IsAniso A)
    (d : BesDat A B ι) {μ 𝓕} (hv : IsVolPair D A μ 𝓕) {ν 𝓝} (hN : IsUnitN B d.e ν 𝓝)
    (hs : ∀ h, EmbRel B A ι (s h) h) (hφ : IsAutFun A φ) (hF : IsAutFun B F) : BesConv ψ d μ 𝓕 ν 𝓝 s φ F := by
  obtain ⟨-, -, -, -, _, -, -⟩ := GlobalTheory.Mem.AdelicGroupTop.adelic_unitary_topology D B
  refine (bes_inv hψ hι d hs hφ hF).integrable d.e_iso hι hA ?_ hv hN
  exact ((hφ.cont.comp continuous_fst).star.mul (hF.cont.comp (((continuous_subtype_val.comp continuous_snd).mul
    ((emb_continuous hι hs).comp continuous_fst)).mul continuous_const))).mul
    ((BesselChar.besChar_continuous ψ hψ.1 d).comp continuous_snd).star
theorem fj_inv {X : ThetaX D} {T : ThetaTied D X} (Wl : WeilTied D X T) {L : HSp D} (d : FJDat L A B ι) (hr : 1 < A.rank)
    (Φ : X.Sch L A) (hs : ∀ h, EmbRel B A ι (s h) h) (hφ : IsAutFun A φ) (hF : IsAutFun B F) :
    IsRatInv ι d.eM fun g n =>
      star (φ g) * F (n * s g) * d.theta Wl.ψ (omZ Wl L A Φ) n g * star (d.chr Wl.ψ n) where
  norm δ γ h n hn := HeisCoord.conj_mem d h hn
  left g n hn γ hγ hq := by
    rw [HeisLaw.chr_mul d hγ hn, HeisCoord.chr_rat d Wl.ψ_std.1 hq, one_mul, mul_assoc γ, hF.left γ hq,
      (GlobalTheory.T.theta_kernel_invariance D X T Wl L A B ι d hr Φ g n hn).1 γ hγ hq]
  conj g n hn γ hγ δ hδ := by
    have h := conj_arg d.isom hs hF hγ hδ g n 1
    rw [mul_one, mul_one] at h
    rw [h, hφ.left γ hγ, (GlobalTheory.T.theta_kernel_invariance D X T Wl L A B ι d hr Φ g n hn).2 γ hγ δ hδ,
      ((HeisCoord.coords_laws D L A B ι d).2.2.2 δ γ hδ n hn).2.2.2]
end Integrands
section Periods
variable {X : ThetaX D} {T : ThetaTied D X} (Wl : WeilTied D X T) {A B : HSp D} {ι : A.V →ₗ[D.host.E] B.V}
structure IsGood (A B : HSp D) (ι : A.V →ₗ[D.host.E] B.V) : Prop where
  sigOK : A.SigOK
  aniso : IsAniso A
  rank : 1 < A.rank
  isom : HSpace.IsIsomEmb A B ι
theorem isGood_step (T : ThetaTied D X) (t : ℕ) {j : ℕ} (hj : j < D.R.m) : IsGood (X.Xs t j) (X.Ys t j) (X.iXYs t j) :=
  ⟨(X.Xs_sig t j hj.le).1, isAniso_Xs T t hj.le, one_lt_rank_Xs X t hj.le, X.iXYs_isom t j hj⟩
theorem isGood_member (T : ThetaTied D X) : IsGood (D.sp.X 0) (D.sp.Y 0) (D.sp.iXY 0) := by
  have h0 := Nat.zero_le D.R.m
  refine ⟨?_, ?_, ?_, D.sp.iXY_isom 0 (by have := D.R.two_le_m; omega)⟩ <;> rw [← X.Xs_rec 0 h0]
  exacts [(X.Xs_sig _ 0 h0).1, isAniso_Xs T _ h0, one_lt_rank_Xs X _ h0]
structure Frame (A B : HSp D) (ι : A.V →ₗ[D.host.E] B.V) {ρ : ℕ} (e : Matrix (Fin B.rank) (Fin ρ) D.host.E) where
  μ : Measure (GA D A)
  𝓕 : Set (GA D A)
  ν : Measure (NFlag B e)
  𝓝 : Set (NFlag B e)
  s : GA D A → GA D B
  vol : IsVolPair D A μ 𝓕
  unit : IsUnitN B e ν 𝓝
  emb : ∀ h, EmbRel B A ι (s h) h
open Classical in

def atFrame {ρ : ℕ} {e : Matrix (Fin B.rank) (Fin ρ) D.host.E} (f : Frame A B ι e → ℂ) : ℂ :=
  if h : Nonempty (Frame A B ι e) then f h.some else 0
section
variable {ρ : ℕ} {e : Matrix (Fin B.rank) (Fin ρ) D.host.E} {f f' f'' : Frame A B ι e → ℂ}
theorem atFrame_add (h : ∀ c, f'' c = f c + f' c) : atFrame f'' = atFrame f + atFrame f' := by
  unfold atFrame; split_ifs
  exacts [h _, (add_zero _).symm]
theorem atFrame_mul (a : ℂ) (h : ∀ c, f' c = a * f c) : atFrame f' = a * atFrame f := by
  unfold atFrame; split_ifs
  exacts [h _, (mul_zero _).symm]
theorem atFrame_eq (c : Frame A B ι e) (h : ∀ c', f c' = f c) : atFrame f = f c := by
  unfold atFrame; rw [dif_pos ⟨c⟩, h]
end
def besVal (d : BesDat A B ι) (φ : X.AF A) (F : X.AF B) : ℂ :=
  atFrame fun c : Frame A B ι d.e => besPer Wl.ψ d c.μ c.𝓕 c.ν c.𝓝 c.s (T.ev A φ) (T.ev B F)
def fjVal {L : HSp D} (d : FJDat L A B ι) (Φ : X.Sch L A) (φ : X.AF A) (F : X.AF B) : ℂ :=
  atFrame fun c : Frame A B ι d.eM => d.per Wl.ψ (omZ Wl L A Φ) c.μ c.𝓕 c.ν c.𝓝 c.s (T.ev A φ) (T.ev B F)
variable (hg : IsGood A B ι)
include hg
theorem besVal_eq (d : BesDat A B ι) (c : Frame A B ι d.e) (φ F) :
    besVal Wl d φ F = besPer Wl.ψ d c.μ c.𝓕 c.ν c.𝓝 c.s (T.ev A φ) (T.ev B F) := by
  refine atFrame_eq c fun c' => ?_
  rw [emb_unique hg.isom c'.emb c.emb]
  exact (bes_inv Wl.ψ_std hg.isom d c.emb (T.ev_aut A φ) (T.ev_aut B F)).integral_eq d.e_iso hg.isom hg.sigOK
    c'.vol c.vol c'.unit c.unit
theorem fjVal_eq {L : HSp D} (d : FJDat L A B ι) (c : Frame A B ι d.eM) (Φ φ F) :
    fjVal Wl d Φ φ F = d.per Wl.ψ (omZ Wl L A Φ) c.μ c.𝓕 c.ν c.𝓝 c.s (T.ev A φ) (T.ev B F) := by
  refine atFrame_eq c fun c' => ?_
  rw [emb_unique hg.isom c'.emb c.emb]
  exact (fj_inv Wl d hg.rank Φ c.emb (T.ev_aut A φ) (T.ev_aut B F)).integral_eq d.isIsoSub hg.isom hg.sigOK
    c'.vol c.vol c'.unit c.unit
theorem bes_conv (d : BesDat A B ι) (c : Frame A B ι d.e) (φ F) :
    BesConv Wl.ψ d c.μ c.𝓕 c.ν c.𝓝 c.s (T.ev A φ) (T.ev B F) :=
  besConv Wl.ψ_std hg.isom hg.aniso d c.vol c.unit c.emb (T.ev_aut A φ) (T.ev_aut B F)
theorem fj_conv {L : HSp D} (d : FJDat L A B ι) (c : Frame A B ι d.eM) (Φ φ F) :
    d.Conv Wl.ψ (omZ Wl L A Φ) c.μ c.𝓕 c.ν c.𝓝 c.s (T.ev A φ) (T.ev B F) :=
  GlobalTheory.T.theta_convolution_anisotropic D X T Wl L A B ι d hg.rank hg.aniso _ _ c.vol.1.1 c.vol.2 _ _ c.unit _ c.emb Φ _ _
    (T.ev_aut A φ) (T.ev_aut B F)
theorem besVal_add_left (d : BesDat A B ι) (φ φ' F) :
    besVal Wl d (φ + φ') F = besVal Wl d φ F + besVal Wl d φ' F :=
  atFrame_add fun c => iterated_add (bes_conv Wl hg d c φ F) (bes_conv Wl hg d c φ' F) fun g n => by
    simp only [besFun, map_add, Pi.add_apply, star_add]; ring
theorem besVal_add_right (d : BesDat A B ι) (φ F F') :
    besVal Wl d φ (F + F') = besVal Wl d φ F + besVal Wl d φ F' :=
  atFrame_add fun c => iterated_add (bes_conv Wl hg d c φ F) (bes_conv Wl hg d c φ F') fun g n => by
    simp only [besFun, map_add, Pi.add_apply]; ring
theorem fjVal_add_left {L : HSp D} (d : FJDat L A B ι) (Φ φ φ' F) :
    fjVal Wl d Φ (φ + φ') F = fjVal Wl d Φ φ F + fjVal Wl d Φ φ' F :=
  atFrame_add fun c => iterated_add (fj_conv Wl hg d c Φ φ F) (fj_conv Wl hg d c Φ φ' F) fun g n => by
    simp only [FJDat.perFun, map_add, Pi.add_apply, star_add]; ring
theorem fjVal_add_right {L : HSp D} (d : FJDat L A B ι) (Φ φ F F') :
    fjVal Wl d Φ φ (F + F') = fjVal Wl d Φ φ F + fjVal Wl d Φ φ F' :=
  atFrame_add fun c => iterated_add (fj_conv Wl hg d c Φ φ F) (fj_conv Wl hg d c Φ φ F') fun g n => by
    simp only [FJDat.perFun, map_add, Pi.add_apply]; ring
omit hg
theorem besVal_smul (d : BesDat A B ι) (a b : ℂ) (φ F) :
    besVal Wl d (a • φ) (b • F) = star a * b * besVal Wl d φ F :=
  atFrame_mul _ fun c => iterated_mul _ fun g n => by
    simp only [besFun, map_smul, Pi.smul_apply, smul_eq_mul, star_mul']; ring
theorem fjVal_smul {L : HSp D} (d : FJDat L A B ι) (a b : ℂ) (Φ φ F) :
    fjVal Wl d Φ (a • φ) (b • F) = star a * b * fjVal Wl d Φ φ F :=
  atFrame_mul _ fun c => iterated_mul _ fun g n => by
    simp only [FJDat.perFun, map_smul, Pi.smul_apply, smul_eq_mul, star_mul']; ring
end Periods
section Record
variable {X : ThetaX D} {T : ThetaTied D X}
abbrev Dat (A B : HSp D) (ι : A.V →ₗ[D.host.E] B.V) : Type :=
  {d : BesDat A B ι // (d.y : GA D B) = 1} ⊕ FJDat (negLine D) A B ι
def Pos (A B : HSp D) (ι : A.V →ₗ[D.host.E] B.V) : Type := {_d : Dat A B ι // IsGood A B ι}
def period (Wl : WeilTied D X T) (A B : HSp D) (ι : A.V →ₗ[D.host.E] B.V) (p : Pos A B ι) (Φ : X.Sch (negLine D) A)
    (φ : X.AF A) (F : X.cusp B) : ℂ :=
  (T.petC A : ℂ) * p.1.elim (fun d => besVal Wl d.1 φ F) fun d => fjVal Wl d Φ φ F
theorem period_smul (Wl : WeilTied D X T) {A B : HSp D} {ι : A.V →ₗ[D.host.E] B.V} (p : Pos A B ι) (Φ) (a b : ℂ) (φ F) :
    period Wl A B ι p Φ (a • φ) (b • F) = star a * b * period Wl A B ι p Φ φ F := by
  obtain ⟨d | d, hg⟩ := p <;>
    simp only [period, Sum.elim_inl, Sum.elim_inr, Submodule.coe_smul, besVal_smul, fjVal_smul] <;> ring
def memberPos (T : ThetaTied D X) (u : D.what₂.Word) : Pos (D.sp.X 0) (D.sp.Y 0) (D.sp.iXY 0) :=
  ⟨.inl ⟨BesselCompare.toBes (IndefiniteRowSideFullHecke.BesselData.memberDatum D u), rfl⟩, isGood_member T⟩
def record (Wl : WeilTied D X T) : ThetaX D :=
  { X with
    fact := factSet Wl
    Pos := Pos
    FJd := fun A _ _ => X.Sch (negLine D) A
    fjAdd := fun _ _ _ => inferInstance
    fjMod := fun _ _ _ => inferInstance
    Bper := period Wl
    Bper_right := fun A B ι p Φ φ => by
      refine ⟨fun F F' => ?_, fun b F => ?_⟩
      · obtain ⟨d | d, hg⟩ := p <;> simp only [period, Sum.elim_inl, Sum.elim_inr, Submodule.coe_add,
          besVal_add_right Wl hg, fjVal_add_right Wl hg, mul_add]
      · have := period_smul Wl p Φ 1 b φ F
        rwa [one_smul, star_one, one_mul] at this
    Bper_add_left := fun A B ι p Φ φ φ' F => by
      obtain ⟨d | d, hg⟩ := p <;> simp only [period, Sum.elim_inl, Sum.elim_inr,
        besVal_add_left Wl hg, fjVal_add_left Wl hg, mul_add]
    Bper_smul_left := fun A B ι p Φ a φ F => by
      have := period_smul Wl p Φ a 1 φ F
      rwa [one_smul, mul_one] at this
    Bper_odd := fun A B ι p ho Φ Φ' φ F => by
      obtain ⟨d | d, hg⟩ := p
      · rfl
      · exact absurd d.even_codim (Nat.not_even_iff_odd.2 ho)
    pos1 := memberPos T
    posSym := memberPos T }
def recordT (Wl : WeilTied D X T) : ThetaTied D (record Wl) := { T with }
def recordW (Wl : WeilTied D X T) : WeilTied D (record Wl) (recordT Wl) :=
  { Wl with om_tw := ⟨Wl.om_tw.1, Wl.om_tw.2, Wl.om_tw.3, Wl.om_tw.4⟩ }
variable (Wl : WeilTied D X T) {A B : HSp D} {ι : A.V →ₗ[D.host.E] B.V}
theorem isBesPos_record (hg : IsGood A B ι) (d : BesDat A B ι) (hy : (d.y : GA D B) = 1) :
    IsBesPos (recordW Wl) d (⟨.inl ⟨d, hy⟩, hg⟩ : Pos A B ι) :=
  fun μ 𝓕 hv ν 𝓝 hN s hs _ φ F _ =>
    congrArg ((T.petC A : ℂ) * ·) (besVal_eq Wl hg d ⟨μ, 𝓕, ν, 𝓝, s, hv, hN, hs⟩ φ F.1)
theorem isFJPos_record (hg : IsGood A B ι) (d : FJDat (negLine D) A B ι) :
    IsFJPos (recordW Wl) (L := negLine D) (LinearEquiv.refl ℂ (X.Sch (negLine D) A)) d (⟨.inr d, hg⟩ : Pos A B ι) :=
  fun μ 𝓕 hv ν 𝓝 hN s hs Φ φ F _ =>
    congrArg ((T.petC A : ℂ) * ·) (fjVal_eq Wl hg d ⟨μ, 𝓕, ν, 𝓝, s, hv, hN, hs⟩ Φ φ F.1)
theorem rank_step (X : ThetaX D) (t : ℕ) {j : ℕ} (hj : j < D.R.m) :
    (X.Ys t j).rank + j + 1 = (X.Xs t j).rank + D.R.m := by
  rw [X.Ys_rank t j hj.le, X.Xs_rank t j hj.le, mul_add, mul_one, Ranks.r]
  omega
def perTied : PerTied (recordW Wl) where
  line := negLine D
  line_neg := isNegLine_negLine D
  eFJ t j _ _ := LinearEquiv.refl ℂ (X.Sch (negLine D) (X.Xs t j))
  bes t _ hj _ d hy := ⟨_, isBesPos_record Wl (isGood_step T t hj) d hy⟩
  fj t _ hj _ d := ⟨_, isFJPos_record Wl (isGood_step T t hj) d⟩
  bes_all t j hj he p := by
    obtain ⟨d | d, hg⟩ := p
    · exact ⟨d.1, d.2, _, isBesPos_record Wl hg d.1 d.2, isTranslSum_refl _⟩
    · have h1 : (X.Xs t j).rank + 2 * d.ρ = (X.Ys t j).rank := d.codim
      have h2 := rank_step X t hj
      have h3 := Nat.even_iff.1 D.R.m_even
      have h4 := Nat.even_iff.1 he
      omega
  fj_only t j hj ho p := by
    obtain ⟨d | d, hg⟩ := p
    · have h1 : (X.Xs t j).rank + 2 * d.1.ρ + 1 = (X.Ys t j).rank := d.1.codim
      have h2 := rank_step X t hj
      have h3 := Nat.even_iff.1 D.R.m_even
      have h4 := Nat.odd_iff.1 ho
      omega
    · exact ⟨d, isFJPos_record Wl hg d⟩
  fact _ _ _ := rfl
def besOf (ho : Odd (B.rank - A.rank)) (p : Pos A B ι) : {d : BesDat A B ι // (d.y : GA D B) = 1} :=
  p.1.elim id fun d => absurd d.even_codim (Nat.not_even_iff_odd.2 ho)
def recordB : BesselTied D (record Wl) (recordT Wl) (recordW Wl) where
  dat _ _ _ ho p := (besOf ho p).1
  dat_y _ _ _ ho p := (besOf ho p).2
  besC _ _ _ _ := 1
  besC_pos _ _ _ _ := one_pos
  besC_one _ _ _ _ := rfl
  bper A B ι ho _ _ _ p _ σ μ 𝓕 hv ν 𝓝 h1 h2 h3 s hs φ F hφ := by
    obtain ⟨d | d, hg⟩ := p
    · rw [one_mul]
      exact isBesPos_record Wl hg d.1 d.2 μ 𝓕 hv ν 𝓝 ⟨h1, h2, h3⟩ s hs σ φ F hφ
    · exact absurd d.even_codim (Nat.not_even_iff_odd.2 ho)
end Record
def SameOffPeriods (X X' : ThetaX D) : Prop :=
  ∃ fact Pos FJd fjAdd fjMod Bper h₁ h₂ h₃ h₄ pos1 posSym,
    X' = { X with
      fact := fact, Pos := Pos, FJd := FJd, fjAdd := fjAdd, fjMod := fjMod, Bper := Bper, Bper_right := h₁,
      Bper_add_left := h₂, Bper_smul_left := h₃, Bper_odd := h₄, pos1 := pos1, posSym := posSym }
def SameTies {X X' : ThetaX D} {T : ThetaTied D X} {T' : ThetaTied D X'} (Wl : WeilTied D X T)
    (Wl' : WeilTied D X' T') : Prop :=
  HEq T'.ev T.ev ∧ HEq T'.eGf T.eGf ∧ T'.petF = T.petF ∧ T'.petR = T.petR ∧ HEq T'.eChr T.eChr ∧
    Wl'.ψ = Wl.ψ ∧ HEq Wl'.evS Wl.evS ∧ HEq Wl'.om Wl.om
end GlobalTheory.Per.Inhab
end


