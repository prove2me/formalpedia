-- Prove2me | Definitions.hex_32.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfBoundedContinuousInvariant
-- name    : Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfBoundedContinuousInvariant
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T08:53:18.543571+00:00
-- url     : https://prove2.me/theorems/3234bc0f-500f-5977-9783-960538048263
-- title:
--   Mem L2 Of Bounded Continuous Invariant
-- statement:
--   Definitions and structural lemmas for Mem L2 Of Bounded Continuous Invariant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/MemL2OfBoundedContinuousInvariant.lean

import Mathlib
import Definitions.hex_dd.hex_96.Def_Development_AbelianVarietyTheory_Definitions_Foundations_WittIndexEqZeroIff
import Definitions.hex_86.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstTermOnMulLeftOfNormalizer
import Definitions.hex_d0.hex_28.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsIwasawaOfIsCompact
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_9f.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__NotIsCuspFunOnePlane_54a59303c9798c82
import Definitions.hex_08.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryActionAtRealPlace
import Definitions.hex_8d.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteVolumeAdelicUnitaryQuotient
import Definitions.hex_b5.hex_21.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothAutomorphicFormRightTranslateFiniteAdelic
import Definitions.hex_02.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSmoothAutomorphicFunctionTranslateAtRealPlace
import Definitions.hex_fc.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinrankOrth
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_bf.hex_1b.Thm_Formalism_L2_Theta_isAutFunSm_const
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_67.hex_05.Thm_GlobalTheory_AdelicU_GQ_eq
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_AdelicU_ModerateGrowth_mul_right
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_2d.hex_31.Thm_GlobalTheory_AutFunCompare_GQ_eq
import Theorems.hex_0f.hex_c0.Thm_GlobalTheory_AutFunCompare_NI_eq
import Theorems.hex_f9.hex_18.Thm_GlobalTheory_AutFunCompare_exists_colSpan
import Theorems.hex_7a.hex_a2.Thm_GlobalTheory_AutFunCompare_isCuspFun_iff
import Theorems.hex_f6.hex_4c.Thm_GlobalTheory_AutFunCompare_isIsoFrame_iff
import Theorems.hex_f1.hex_29.Thm_GlobalTheory_AutFunCompare_isIsotropic_iff
import Theorems.hex_35.hex_e6.Thm_GlobalTheory_AutFunCompare_mem_perp_colSpan
import Theorems.hex_2a.hex_d0.Thm_GlobalTheory_AutFunCompare_repr_vecOf
import Theorems.hex_aa.hex_b1.Thm_GlobalTheory_AutFunCompare_unipRad_cocompact
import Theorems.hex_5a.hex_35.Thm_GlobalTheory_AutomorphicL2Unitary_aestronglyMeasurable_quotMeasure_iff_lift
import Theorems.hex_8a.hex_3a.Thm_GlobalTheory_CuspDecay_Model_isCuspFun_zero
import Theorems.hex_a4.hex_86.Thm_GlobalTheory_CuspDecay_Model_isIsoFrame_plane
import Theorems.hex_14.hex_4d.Thm_GlobalTheory_CuspDecay_Model_not_isCuspFun_const
import Theorems.hex_55.hex_a7.Thm_GlobalTheory_CuspDecay_bounded_of_cuspForm
import Theorems.hex_a0.hex_75.Thm_GlobalTheory_CuspDecay_measure_lt_top
import Theorems.hex_0e.hex_6b.Thm_GlobalTheory_Cusp_Cocompact_constTermOn_add
import Theorems.hex_93.hex_2e.Thm_GlobalTheory_Cusp_Cocompact_constTermOn_const
import Theorems.hex_02.hex_65.Thm_GlobalTheory_Cusp_Cocompact_constTermOn_eq_zero_iff
import Theorems.hex_4c.hex_61.Thm_GlobalTheory_Cusp_IsoFlag_k_le_wittIndex
import Theorems.hex_12.hex_e4.Thm_GlobalTheory_Cusp_IsoFlag_unip_single
import Theorems.hex_ee.hex_d9.Thm_GlobalTheory_Cusp_le_wittIndex_iff
import Theorems.hex_5d.hex_69.Thm_GlobalTheory_Cusp_wittIndex_pos_iff
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_d3.hex_4e.Thm_GlobalTheory_Mem_AutSpace_isAutFunSm_add
import Theorems.hex_5e.hex_80.Thm_GlobalTheory_Mem_AutSpace_isAutFunSm_smul
import Theorems.hex_59.hex_07.Thm_GlobalTheory_Mem_VolFin_finVol
import Theorems.hex_3b.hex_50.Thm_GlobalTheory_OpTrace_IsTraceClass_add
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_e1.hex_3a.Thm_GlobalTheory_WittLow_wittLowEx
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
import Theorems.hex_49.hex_7f.Thm_P2M_GlobalTheory_SmoothForms_HeightCoset_infMat_mul__652bf5f82d5c
import Theorems.hex_6f.hex_04.Thm_P2M_GlobalTheory_SmoothForms_HeightCoset_infMat_one__9a2666051a2e
import Theorems.hex_50.hex_96.Thm_P2M_GlobalTheory_SmoothForms_NormInf_infMat_mul__d98322397751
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
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj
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
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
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
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.Doubling.flatSec_self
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Mem.Th GlobalTheory.Doubling GlobalTheory.OpTrace
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (perp IsIsotropic extSub coordR act unipRad parab)
open GlobalTheory.AutFunCompare (vecOf colSpan repr_vecOf)
open scoped TensorProduct ComplexConjugate InnerProductSpace
namespace GlobalTheory.Cusp
section Span
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
  {hc : CMData F E} {V : HSpace E} {R : Type} [CommRing R] [Algebra F R]
end Span
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D}
section Groups
variable (𝔉 : IsoFlag V)
abbrev PA : Subgroup (GA D V) := 𝔉.par D.sp.cm (AF D.host.F)
abbrev NA : Subgroup (GA D V) := 𝔉.unip D.sp.cm (AF D.host.F)
abbrev PQ : Subgroup (PA 𝔉) := (GQ V).subgroupOf (PA 𝔉)
abbrev NQ : Subgroup (NA 𝔉) := (GQ V).subgroupOf (NA 𝔉)
abbrev PLoc (v : HeightOneSpectrum (𝓞 D.host.F)) : Subgroup (AdelicU.GLoc D.sp.cm.sig V.gram v) :=
  𝔉.par D.sp.cm (Fv D.host.F v)
abbrev NLoc (v : HeightOneSpectrum (𝓞 D.host.F)) : Subgroup (AdelicU.GLoc D.sp.cm.sig V.gram v) :=
  𝔉.unip D.sp.cm (Fv D.host.F v)
abbrev PArch (w : InfinitePlace D.host.F) : Subgroup (AdelicU.GArch D.sp.cm.sig V.gram w) := 𝔉.par D.sp.cm w.Completion
abbrev NArch (w : InfinitePlace D.host.F) : Subgroup (AdelicU.GArch D.sp.cm.sig V.gram w) := 𝔉.unip D.sp.cm w.Completion
variable {r : ℕ} {C : Matrix (Fin V.rank) (Fin r) D.host.E}
theorem colSpan_le_perp_iff : colSpan V C ≤ perp V (colSpan V C) ↔
    Formalism.UG.cT (D.sp.cm.sig : D.host.E →+* D.host.E) C * V.gram * C = 0 := by
  rw [colSpan, Submodule.span_le, Set.range_subset_iff]
  change (∀ k, _ ∈ perp V (colSpan V C)) ↔ _
  simp only [AutFunCompare.mem_perp_colSpan D.sp.cm, repr_vecOf]
  exact ⟨fun h => Matrix.ext fun a k => congrFun (h k) a, fun h k => funext fun a => congrFun (congrFun h a) k⟩
theorem linearIndependent_vecOf (h : LinearIndependent D.host.E Cᵀ) :
    LinearIndependent D.host.E fun k => vecOf V (Cᵀ k) := h.map' V.frame.equivFun.symm.toLinearMap (LinearEquiv.ker _)
def frameFlag (hC : IsIsoFrame V C) : IsoFlag V := .single ((AutFunCompare.isIsoFrame_iff V C).1 hC).2
theorem NA_frameFlag (hC : IsIsoFrame V C) : NA (frameFlag hC) = NI V C :=
  (IsoFlag.unip_single _ _ _).trans (AutFunCompare.NI_eq V C).symm
def columnFlag (hC : IsIsoSub V C) : IsoFlag V :=
  .ofVectors (fun k => vecOf V (Cᵀ k)) (linearIndependent_vecOf hC.1) fun a b =>
    mem_perp.1 (colSpan_le_perp_iff.2 hC.2 (Submodule.subset_span ⟨a, rfl⟩)) _ (Submodule.subset_span ⟨b, rfl⟩)
end Groups
section Const
def constTerm (𝔉 : IsoFlag V) (φ : GA D V → ℂ) : GA D V → ℂ := constTermOn (GQ V) (NA 𝔉) φ
variable {𝔉 : IsoFlag V} {φ : GA D V → ℂ}
theorem cocompact_single {W : Submodule D.host.E V.V} (hW : IsIsotropic V W) : Cocompact (GQ V) (NA (.single hW)) := by
  rw [NA, IsoFlag.unip_single, AutFunCompare.GQ_eq]
  exact AutFunCompare.unipRad_cocompact D.sp.cm V W hW
theorem isCuspFun_iff (hφ : LeftInv (GQ V) φ) :
    IsCuspFun V φ ↔ ∀ (W : Submodule D.host.E V.V) (hW : IsIsotropic V W), constTerm (.single hW) φ = 0 := by
  let Z : Subgroup (GA D V) → Prop := fun N => ∀ (μ : Measure N) (𝓕 : Set N), μ.IsHaarMeasure →
    IsFundamentalDomain ((GQ V).subgroupOf N) 𝓕 μ → ∀ g, ∫ n in 𝓕, φ ((n : GA D V) * g) ∂μ = 0
  have key : ∀ {W} (hW : IsIsotropic V W), constTerm (.single hW) φ = 0 ↔ Z (NA (.single hW)) := fun hW =>
    ⟨fun h μ 𝓕 _ h𝓕 g => ((cocompact_single hW).constTermOn_eq_zero_iff h𝓕 hφ g).1 (congrFun h g),
      fun h => funext fun g => ((cocompact_single hW).constTermOn_eq_zero_iff
        (isFundamentalDomain_stdDom _ Measure.haar) hφ g).2 (h _ _ inferInstance (isFundamentalDomain_stdDom _ _) g)⟩
  refine ⟨fun h W hW => ?_, fun h r C hC => ?_⟩
  · obtain ⟨r, C, hC, rfl⟩ := (AutFunCompare.isIsotropic_iff V W).1 hW
    exact (key hW).2 ((congrArg Z (NA_frameFlag hC)).mpr (h r C hC))
  · exact (congrArg Z (NA_frameFlag hC)).mp ((key _).1 (h _ _))
theorem isCuspFun_rTr (h : IsCuspFun V φ) (k : GA D V) : IsCuspFun V (rTr V k φ) :=
  fun r C hC μ 𝓕 hμ h𝓕 g => by simpa only [rTr, mul_assoc] using h r C hC μ 𝓕 hμ h𝓕 (g * k)
variable (V) in

def cuspCont : Submodule ℂ (GA D V → ℂ) where
  carrier := {φ | Continuous φ ∧ LeftInv (GQ V) φ ∧ IsCuspFun V φ}
  zero_mem' := ⟨continuous_zero, fun _ _ _ => rfl, CuspDecay.Model.isCuspFun_zero V⟩
  add_mem' := fun {φ ψ} h h' =>
    have hl : LeftInv (GQ V) (φ + ψ) := fun γ hγ g => congrArg₂ (· + ·) (h.2.1 γ hγ g) (h'.2.1 γ hγ g)
    ⟨h.1.add h'.1, hl, (isCuspFun_iff hl).2 fun W hW => funext fun x =>
      ((cocompact_single hW).constTermOn_add h.2.1 h.1 h'.2.1 h'.1 x).trans <| by
        rw [show constTermOn _ _ φ x = 0 from congrFun ((isCuspFun_iff h.2.1).1 h.2.2 W hW) x,
          show constTermOn _ _ ψ x = 0 from congrFun ((isCuspFun_iff h'.2.1).1 h'.2.2 W hW) x]
        simp⟩
  smul_mem' := fun c φ h => ⟨h.1.const_smul c, fun γ hγ g => congrArg (c • ·) (h.2.1 γ hγ g),
    fun r C hC μ 𝓕 hμ h𝓕 g => (integral_const_mul c _).trans (by rw [h.2.2 r C hC μ 𝓕 hμ h𝓕 g, mul_zero])⟩
theorem rTr_mem_cuspCont (h : φ ∈ cuspCont V) (k : GA D V) : rTr V k φ ∈ cuspCont V :=
  ⟨h.1.comp (continuous_mul_const k), h.2.1.mul_right k, isCuspFun_rTr h.2.2 k⟩
end Const
section L2
variable (V) (μ : Measure (GA D V))
def cuspContinuousL2 [μ.IsMulLeftInvariant] : Submodule ℂ (DividedPowerChartLift V μ) where
  carrier := {F | ∃ φ ∈ cuspCont V, lift (GQ V) F =ᵐ[μ] φ}
  zero_mem' := ⟨0, zero_mem _, ae_quotMeasure_iff.1 (Lp.coeFn_zero ℂ 2 _)⟩
  add_mem' := fun {F F'} ⟨_, h, e⟩ ⟨_, h', e'⟩ =>
    ⟨_, add_mem h h', Filter.EventuallyEq.trans (ae_quotMeasure_iff.1 (Lp.coeFn_add F F')) (e.add e')⟩
  smul_mem' := fun c F ⟨_, h, e⟩ =>
    ⟨_, Submodule.smul_mem _ c h, Filter.EventuallyEq.trans (ae_quotMeasure_iff.1 (Lp.coeFn_smul c F)) (e.const_smul c)⟩
def L2cusp [μ.IsMulLeftInvariant] : Submodule ℂ (DividedPowerChartLift V μ) := (cuspContinuousL2 V μ).topologicalClosure
def IsCuspAE (F : DividedPowerChartLift V μ) : Prop := ∀ 𝔉 : IsoFlag V, 𝔉.Proper → constTerm 𝔉 (lift (GQ V) F) =ᵐ[μ] 0
variable {V μ} {φ ψ : GA D V → ℂ}
theorem toL2_mem_cuspidal [μ.IsMulLeftInvariant] (h : MemL2Quotient (GQ V) μ φ) (hφ : φ ∈ cuspCont V) : h.toL2 ∈ L2cusp V μ :=
  Submodule.le_topologicalClosure _ ⟨φ, hφ, h.lift_toL2_ae_eq⟩
variable (V μ) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
theorem isSubrep_L2cusp : IsSubrep (RG V μ) (L2cusp V μ) :=
  isSubrep_topologicalClosure fun g F ⟨_, h, e⟩ => ⟨_, rTr_mem_cuspCont h g,
    (lift_R g F).trans ((measurePreserving_mul_right μ g).quasiMeasurePreserving.ae e)⟩
omit [μ.IsMulRightInvariant] in

instance : CompleteSpace (L2cusp V μ) := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
abbrev Rcusp : GA D V →* (L2cusp V μ →L[ℂ] L2cusp V μ) := (isSubrep_L2cusp V μ).rep
abbrev RcuspOp (f : GA D V → ℂ) : L2cusp V μ →L[ℂ] L2cusp V μ := repOp (Rcusp V μ) μ f
end L2
section Forms
variable (θ : InfF D) (V : HSp D)
def IsCartanFrame (A : CptF V) : Prop :=
  ∀ τ, (A τ)ᴴ * Formalism.UG.Jpq (V.sig (tauE D τ)).1 (V.sig (tauE D τ)).2 * A τ = gramAt D V τ
theorem isKC_mul {p q : ℕ} {a b : Mat p q} (ha : IsKC a) (hb : IsKC b) : IsKC (a * b) := fun i j h =>
  Matrix.mul_apply.trans <| Finset.sum_eq_zero fun k _ => by
    by_cases e : sameBlock i k
    · rw [hb k j fun e' => h (by cases i <;> cases j <;> cases k <;> simp_all [sameBlock]), mul_zero]
    · rw [ha i k e, zero_mul]
def blockAlg {p q n : ℕ} (A : Matrix (Fin p ⊕ Fin q) (Fin n) ℂ) : Subalgebra ℂ (Matrix (Fin n) (Fin n) ℂ) where
  carrier := {g | ∃ b : Mat p q, IsKC b ∧ b * A = A * g}
  mul_mem' := fun ⟨a, ha, e⟩ ⟨b, hb, e'⟩ =>
    ⟨a * b, isKC_mul ha hb, by rw [Matrix.mul_assoc, e', ← Matrix.mul_assoc, e, Matrix.mul_assoc]⟩
  add_mem' := fun ⟨a, ha, e⟩ ⟨b, hb, e'⟩ => ⟨a + b, fun i j h => by rw [Matrix.add_apply, ha i j h, hb i j h, add_zero],
    by rw [Matrix.add_mul, e, e', Matrix.mul_add]⟩
  algebraMap_mem' c := ⟨c • 1, fun i j h => by
    rw [Matrix.smul_apply, Matrix.one_apply_ne (by rintro rfl; cases i <;> exact h trivial), smul_zero],
    by simp [Algebra.algebraMap_eq_smul_one]⟩
def Kinf (A : CptF V) : Subgroup (GA D V) where
  carrier := {g | IsKinf θ V A g}
  one_mem' := ⟨one_mem _, fun τ => by
    rw [SmoothForms.HeightCoset.infMat_one']; exact (blockAlg (A τ)).one_mem⟩
  mul_mem' := fun h h' => ⟨mul_mem h.1 h'.1, fun τ => by
    rw [SmoothForms.HeightCoset.infMat_mul']; exact (blockAlg (A τ)).mul_mem (h.2 τ) (h'.2 τ)⟩
  inv_mem' := fun {g} h => ⟨inv_mem h.1, fun τ => by
    have e : infMat D.sp.cm.sig V.gram (θ τ) g⁻¹ * infMat D.sp.cm.sig V.gram (θ τ) g = 1 := by
      rw [← SmoothForms.HeightCoset.infMat_mul', inv_mul_cancel, SmoothForms.HeightCoset.infMat_one']
    obtain ⟨s, hs⟩ := (LinearMap.injective_iff_surjective (f := LinearMap.mulLeft ℂ (⟨_, h.2 τ⟩ : blockAlg (A τ)))).1
      (fun a b hab => Subtype.ext (by
        simpa only [← Matrix.mul_assoc, e, Matrix.one_mul, LinearMap.mulLeft_apply, MulMemClass.coe_mul] using
          congrArg (fun z : blockAlg (A τ) => infMat D.sp.cm.sig V.gram (θ τ) g⁻¹ * z.1) hab)) 1
    have h1 : infMat D.sp.cm.sig V.gram (θ τ) g * s.1 = 1 := congrArg Subtype.val hs
    have h2 : infMat D.sp.cm.sig V.gram (θ τ) g⁻¹ = s.1 := by
      rw [← Matrix.mul_one (infMat _ _ _ g⁻¹), ← h1, ← Matrix.mul_assoc, e, Matrix.one_mul]
    exact h2 ▸ s.2⟩
variable (K : Subgroup (GA D V))
def autForms : Submodule ℂ (GA D V → ℂ) where
  carrier := {φ | IsAutFunSm θ V φ ∧ IsKFinite K φ}
  zero_mem' := ⟨isAutFunSm_const θ V 0, .of_invariant fun _ _ _ => rfl⟩
  add_mem' := fun h h' => ⟨Mem.AutSpace.isAutFunSm_add h.1 h'.1, h.2.add h'.2⟩
  smul_mem' := fun c _ h => ⟨Mem.AutSpace.isAutFunSm_smul c h.1,
    let ⟨W, hW, e⟩ := isKFinite_iff.1 h.2
    isKFinite_iff.2 ⟨W, hW, fun k hk => W.smul_mem c (e k hk)⟩⟩
def cuspForms : Submodule ℂ (GA D V → ℂ) := autForms θ V K ⊓ cuspCont V
abbrev A0 (A : CptF V) : Submodule ℂ (GA D V → ℂ) := cuspForms θ V (Kinf θ V A)
abbrev petersson (μ : Measure (GA D V)) (φ ψ : GA D V → ℂ) : ℂ := pet (GQ V) μ φ ψ
variable {θ V K} {A : CptF V} {φ ψ : GA D V → ℂ} {μ : Measure (GA D V)}
theorem mem_cuspForms : φ ∈ cuspForms θ V K ↔ IsCuspForm θ V φ ∧ IsKFinite K φ :=
  ⟨fun h => ⟨⟨h.1.1, h.2.2.2⟩, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1.1.cont, h.1.1.left, h.1.2⟩⟩
instance isFiniteMeasure_autMeasure [μ.IsHaarMeasure] : IsFiniteMeasure (autMeasure V μ) :=
  ⟨(quotMeasure_univ (isFundamentalDomain_stdDom _ μ)).trans_lt
    (CuspDecay.measure_lt_top Mem.VolFin.finVol V μ _ inferInstance (isFundamentalDomain_stdDom _ μ))⟩
theorem memL2_of_bounded_continuous_invariant [μ.IsHaarMeasure] (hl : LeftInv (GQ V) φ) (hc : Continuous φ) {C : ℝ} (hC : ∀ g, ‖φ g‖ ≤ C) :
    MemL2Quotient (GQ V) μ φ :=
  ⟨hl, .of_bound (aestronglyMeasurable_quotMeasure_iff_lift.2 (hl.lift_descend.symm ▸ hc.aestronglyMeasurable)) C
    (.of_forall fun _ => hC _)⟩
theorem memL2_of_cusp_form (hP : Published.CuspRapidDecay) (hθ : IsInfFam θ) [μ.IsHaarMeasure] (h : IsCuspForm θ V φ) :
    MemL2Quotient (GQ V) μ φ :=
  let ⟨_, hC⟩ := CuspDecay.bounded_of_cuspForm hP hθ h.1 h.2
  memL2_of_bounded_continuous_invariant h.1.left h.1.cont hC
variable (K μ) in

def cuspToL2 (hP : Published.CuspRapidDecay) (hθ : IsInfFam θ) [μ.IsHaarMeasure] : cuspForms θ V K →ₗ[ℂ] L2cusp V μ where
  toFun φ := ⟨_, toL2_mem_cuspidal (memL2_of_cusp_form hP hθ (mem_cuspForms.1 φ.2).1) φ.2.2⟩
  map_add' φ ψ := Subtype.ext (MemLp.toLp_add (memL2_of_cusp_form hP hθ (mem_cuspForms.1 φ.2).1).2
    (memL2_of_cusp_form hP hθ (mem_cuspForms.1 ψ.2).1).2)
  map_smul' c φ := Subtype.ext (MemLp.toLp_const_smul c (memL2_of_cusp_form hP hθ (mem_cuspForms.1 φ.2).1).2)
theorem petersson_conj_symm (φ ψ : GA D V → ℂ) : conj (petersson V μ ψ φ) = petersson V μ φ ψ :=
  integral_conj.symm.trans (integral_congr_ae (.of_forall fun _ => by simp [mul_comm]))
theorem petersson_smul_left (c : ℂ) (φ ψ : GA D V → ℂ) : petersson V μ (c • φ) ψ = c * petersson V μ φ ψ :=
  (integral_congr_ae (.of_forall fun _ => mul_assoc _ _ _)).trans (integral_const_mul c _)
end Forms
section Witt
theorem le_wittIndex_iff_isIsoSub {i : ℕ} :
    i ≤ wittIndex V ↔ ∃ C : Matrix (Fin V.rank) (Fin i) D.host.E, IsIsoSub V C := by
  refine ⟨fun h => ?_, fun ⟨_, hC⟩ => (columnFlag hC).k_le_wittIndex⟩
  obtain ⟨W, hW, e⟩ := le_wittIndex_iff.1 h
  obtain ⟨r, C, hC, rfl⟩ := AutFunCompare.exists_colSpan V W
  obtain rfl : r = i := ((finrank_span_eq_card (linearIndependent_vecOf hC)).trans (Fintype.card_fin r)).symm.trans e
  exact ⟨C, hC, colSpan_le_perp_iff.1 hW⟩
theorem wittIndex_eq_zero_iff_isAniso : wittIndex V = 0 ↔ IsAniso V := by
  rw [← not_iff_not, ← Ne, ← Nat.pos_iff_ne_zero, wittIndex_pos_iff, IsAniso]
  push Not
  exact ⟨fun ⟨W, hW⟩ => let ⟨r, C, hC, _⟩ := (AutFunCompare.isIsotropic_iff V W).1 hW; ⟨r, C, hC⟩,
    fun ⟨_, C, hC⟩ => ⟨_, ((AutFunCompare.isIsoFrame_iff V C).1 hC).2⟩⟩
theorem exists_isWittLower_iff {i : ℕ} : (∃ V' : HSp D, IsWittLower V V' i ∧ V'.SigOK) ↔ i ≤ wittIndex V :=
  ⟨fun ⟨_, ⟨_, _, _, C, hC, _⟩, _⟩ => le_wittIndex_iff_isIsoSub.2 ⟨C, hC⟩,
    fun h => WittLow.wittLowEx D V i (le_wittIndex_iff_isIsoSub.1 h)⟩
variable (V) in

def minusHyp (i : ℕ) (h : i ≤ wittIndex V) : HSp D := (exists_isWittLower_iff.2 h).choose
end Witt
section Examples
open CuspDecay.Model
def planeFlag (D : D7) : IsoFlag (plane D) := frameFlag (isIsoFrame_plane D)
example (D : D7) (c : ℂ) (x : GA D (plane D)) : constTerm (planeFlag D) (fun _ => c) x = c :=
  (cocompact_single ((AutFunCompare.isIsoFrame_iff _ _).1 (isIsoFrame_plane D)).2).constTermOn_const c x
example (θ : InfF D) (K : Subgroup (GA D V)) : (fun _ => (1 : ℂ)) ∈ cuspForms θ V K ↔ wittIndex V = 0 := by
  rw [wittIndex_eq_zero_iff_isAniso, mem_cuspForms]
  exact ⟨fun h r C hC => not_isCuspFun_const V hC one_ne_zero h.1.2,
    fun h => ⟨⟨isAutFunSm_const θ V 1, fun r C hC => absurd hC (h r C)⟩, .of_invariant fun _ _ _ => rfl⟩⟩
example (μ : Measure (GA D V)) (φ ψ : GA D V → ℂ) :
    petersson V μ φ (Complex.I • ψ) = -Complex.I * petersson V μ φ ψ := by
  rw [← petersson_conj_symm, petersson_smul_left, map_mul, Complex.conj_I, petersson_conj_symm]
end Examples
end GlobalTheory.Cusp
end


