-- Prove2me | Definitions.hex_52.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EisValueAtIffEisPoleLE
-- name    : Development_AbelianVarietyTheory_Definitions_Foundations_EisValueAtIffEisPoleLE
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T09:04:53.419511+00:00
-- url     : https://prove2.me/theorems/529758da-b8a9-5ed7-a96c-c79dfbfbd7c5
-- title:
--   Eis Value At Iff Eis Pole LE
-- statement:
--   Definitions and structural lemmas for Eis Value At Iff Eis Pole LE, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/EisValueAtIffEisPoleLE.lean

import Mathlib
import Definitions.hex_32.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfBoundedContinuousInvariant
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Definitions.hex_e7.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRestrictedProdFinAwayIffIsProdMeasureFinAway
import Definitions.hex_46.hex_50.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AnalyticOnNhdTsumNpow
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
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
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ff.hex_1a.Thm_GlobalTheory_AdelicU_IsModerate_smul
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_5a.hex_08.Thm_GlobalTheory_AdelicU_IsRestrictedProd_smul
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_AdelicU_ModerateGrowth_mul_right
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_4e.hex_8a.Thm_GlobalTheory_Cont_CoeffAt_const_mul
import Theorems.hex_bc.hex_a4.Thm_GlobalTheory_Cont_ValueAt_const_mul
import Theorems.hex_9c.hex_a8.Thm_GlobalTheory_Cont_coeffAt_zero
import Theorems.hex_f9.hex_c4.Thm_GlobalTheory_Cont_holValueAt_const
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_e2.hex_72.Thm_GlobalTheory_Doubling_mem_siegelOf
import Theorems.hex_c7.hex_f3.Thm_GlobalTheory_Doubling_unitFin_ideleAtInf
import Theorems.hex_b6.hex_ae.Thm_GlobalTheory_Doubling_unitFin_ideleAt_self
import Theorems.hex_34.hex_4b.Thm_GlobalTheory_Doubling_unitInf_ideleAt
import Theorems.hex_f3.hex_2d.Thm_GlobalTheory_Doubling_unitInf_ideleAtInf_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_2e.hex_18.Thm_GlobalTheory_Eis_CosetConv_smul
import Theorems.hex_3c.hex_fb.Thm_GlobalTheory_Eis_cosetConv_mul_right
import Theorems.hex_21.hex_c1.Thm_GlobalTheory_Eis_cosetSum_indicator
import Theorems.hex_9a.hex_7d.Thm_GlobalTheory_Eis_cosetSum_mul_right
import Theorems.hex_05.hex_71.Thm_GlobalTheory_Eis_cosetSum_of_le
import Theorems.hex_cf.hex_4a.Thm_GlobalTheory_Eis_cosetSum_smul
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_b5.hex_55.Thm_GlobalTheory_LFun_UnrAt_mul
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_LFun_val_inv
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_60.hex_67.Thm_GlobalTheory_OpTrace_IsHilbertSchmidt_smul
import Theorems.hex_8b.hex_4f.Thm_GlobalTheory_OpTrace_IsTraceClass_smul
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_7a.hex_50.Thm_GlobalTheory_RestrMeas_IsCylProd_smul
import Theorems.hex_6b.hex_8a.Thm_GlobalTheory_RestrMeas_IsHaarProd_smul
import Theorems.hex_7b.hex_f0.Thm_GlobalTheory_RestrMeas_normHaar_self
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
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
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj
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
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul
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
attribute [local simp] GlobalTheory.AdelicU.restrictedEquiv_apply
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.Cont.coeffAt_zero
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAtInf
attribute [local simp] GlobalTheory.Doubling.unitFin_ideleAt_self
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAt
attribute [local simp] GlobalTheory.Doubling.unitInf_ideleAtInf_self
attribute [local simp] GlobalTheory.Doubling.val_aOf
attribute [local simp] GlobalTheory.Doubling.val_leviOf
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LFun.val_inv
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.RestrMeas.normHaar_self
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
namespace GlobalTheory.Eis
open scoped NNReal ENNReal ComplexConjugate
open Filter Topology Set MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.Pj GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.Cont
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (V : HSp D)
abbrev SiegelCosets : Type := Cosets (siegel V) (GQ (dblSp V))
def eis (Φ : GA D (dblSp V) → ℂ) : GA D (dblSp V) → ℂ := cosetSum (siegel V) (GQ (dblSp V)) Φ
def EisConv (Φ : GA D (dblSp V) → ℂ) (g : GA D (dblSp V)) : Prop := CosetConv (siegel V) (GQ (dblSp V)) Φ g
def SphConv (a : GL (Fin V.rank) (AE D)) : Prop := ∀ σ : ℝ, (V.rank : ℝ) / 2 < σ →
  Summable fun q : SiegelCosets V => (hgt V a (q.out : GQ (dblSp V)) : ℝ) ^ (σ + (V.rank : ℝ) / 2)
def sph (a : GL (Fin V.rank) (AE D)) (s : ℂ) : GA D (dblSp V) → ℂ := fun g => npow (hgt V a g) (s + (V.rank : ℂ) / 2)
section Family
variable (Φ : ℂ → GA D (dblSp V) → ℂ)
def IsEisFamily : Prop := ∀ s : ℂ, (V.rank : ℝ) / 2 < s.re → LeftInv (siegelQ V) (Φ s) ∧ ∀ g, EisConv V (Φ s) g
def eisSer (g : GA D (dblSp V)) : ℂ → ℂ := fun s => eis V (Φ s) g
def IsEisExt (U : Set ℂ) (E : ℂ → GA D (dblSp V) → ℂ) : Prop :=
  IsEisFamily V Φ ∧ IsRightDomain U ∧ (∀ g, MeromorphicOn (E · g) U) ∧ ∀ s : ℂ, (V.rank : ℝ) / 2 < s.re → E s = eis V (Φ s)
def IsEisHolExt (U : Set ℂ) (E : ℂ → GA D (dblSp V) → ℂ) : Prop :=
  IsEisFamily V Φ ∧ IsRightDomain U ∧ (∀ g, AnalyticOnNhd ℂ (E · g) U) ∧ ∀ s : ℂ, (V.rank : ℝ) / 2 < s.re → E s = eis V (Φ s)
def EisContinues : Prop := IsEisFamily V Φ ∧ ∀ g, Continues (eisSer V Φ g)
def EisValueAt (s₀ : ℂ) (φ : GA D (dblSp V) → ℂ) : Prop := IsEisFamily V Φ ∧ ∀ g, HolValueAt (eisSer V Φ g) s₀ (φ g)
def EisCoeffAt (s₀ : ℂ) (n : ℤ) (φ : GA D (dblSp V) → ℂ) : Prop :=
  IsEisFamily V Φ ∧ ∀ g, CoeffAt (eisSer V Φ g) s₀ n (φ g)
def EisPoleLE (s₀ : ℂ) (k : ℕ) : Prop := IsEisFamily V Φ ∧ ∀ g, PoleLE (eisSer V Φ g) s₀ k
def eisCont (s : ℂ) : GA D (dblSp V) → ℂ := fun g => cont (eisSer V Φ g) s
def eisLaurent (s₀ : ℂ) (n : ℤ) : GA D (dblSp V) → ℂ := fun g => laurent (eisSer V Φ g) s₀ n
end Family
section Integral
variable (μ : (AE D)ˣ →* Circle)
def dblIntegrand (E : GA D (dblSp V) → ℂ) (f₁ f₂ : GA D V → ℂ) : GA D V × GA D V → ℂ :=
  fun g => E (io V g) * conj (f₁ g.1) * f₂ g.2 * (μ (detA V g.2) : ℂ)⁻¹
def dblIntegrandQ (E : GA D (dblSp V) → ℂ) (f₁ f₂ : GA D V → ℂ) : AutQ V × AutQ V → ℂ :=
  fun q => dblIntegrand V μ E f₁ f₂ (q.1.out, q.2.out)
variable (m : Measure (GA D V))
def dblInt (E : GA D (dblSp V) → ℂ) (f₁ f₂ : GA D V → ℂ) : ℂ :=
  ∫ q, dblIntegrandQ V μ E f₁ f₂ q ∂(autMeasure V m).prod (autMeasure V m)
def DblConv (E : GA D (dblSp V) → ℂ) (f₁ f₂ : GA D V → ℂ) : Prop :=
  LeftInv ((GQ V).prod (GQ V)) (dblIntegrand V μ E f₁ f₂) ∧
    Integrable (dblIntegrandQ V μ E f₁ f₂) ((autMeasure V m).prod (autMeasure V m))
variable (Φ : ℂ → GA D (dblSp V) → ℂ) (f₁ f₂ : GA D V → ℂ)
def zeta : ℂ → ℂ := fun s => dblInt V μ m (eis V (Φ s)) f₁ f₂
def IsZetaFamily : Prop := IsEisFamily V Φ ∧ ∀ s : ℂ, (V.rank : ℝ) / 2 < s.re → DblConv V μ m (eis V (Φ s)) f₁ f₂
def ZetaContinues : Prop := IsZetaFamily V μ m Φ f₁ f₂ ∧ Continues (zeta V μ m Φ f₁ f₂)
def ZetaValueAt (s₀ c : ℂ) : Prop := IsZetaFamily V μ m Φ f₁ f₂ ∧ ValueAt (zeta V μ m Φ f₁ f₂) s₀ c
def ZetaHolValueAt (s₀ c : ℂ) : Prop := IsZetaFamily V μ m Φ f₁ f₂ ∧ HolValueAt (zeta V μ m Φ f₁ f₂) s₀ c
def ZetaCoeffAt (s₀ : ℂ) (n : ℤ) (c : ℂ) : Prop := IsZetaFamily V μ m Φ f₁ f₂ ∧ CoeffAt (zeta V μ m Φ f₁ f₂) s₀ n c
end Integral
variable {V} {a : GL (Fin V.rank) (AE D)} {μ : (AE D)ˣ →* Circle}
section One
variable {Φ Ψ : GA D (dblSp V) → ℂ} {g : GA D (dblSp V)} {s : ℂ}
theorem eis_rTr (k : GA D (dblSp V)) (Φ : GA D (dblSp V) → ℂ) : eis V (rTr _ k Φ) = rTr _ k (eis V Φ) :=
  funext (cosetSum_mul_right Φ k)
theorem eis_smul (c : ℂ) (Φ : GA D (dblSp V) → ℂ) : eis V (c • Φ) = c • eis V Φ := funext (cosetSum_smul c Φ)
end One
section Families
variable {Φ Ψ E : ℂ → GA D (dblSp V) → ℂ} {φ ψ : GA D (dblSp V) → ℂ} {U : Set ℂ} {s s₀ : ℂ} {n : ℤ} {k : ℕ}
theorem IsEisFamily.smul (h : IsEisFamily V Φ) (c : ℂ → ℂ) : IsEisFamily V (c • Φ) := fun s hs =>
  ⟨fun γ hγ g => congrArg (c s • ·) ((h s hs).1 γ hγ g), fun g => ((h s hs).2 g).smul (c s)⟩
theorem IsEisFamily.rTr (h : IsEisFamily V Φ) (x : GA D (dblSp V)) : IsEisFamily V fun s => rTr _ x (Φ s) := fun s hs =>
  ⟨(h s hs).1.mul_right x, fun g => (cosetConv_mul_right (Φ s) x g).2 ((h s hs).2 _)⟩
theorem EisCoeffAt.smul (h : EisCoeffAt V Φ s₀ n φ) (c : ℂ) : EisCoeffAt V (c • Φ) s₀ n (c • φ) :=
  ⟨h.1.smul fun _ => c, fun g => ((h.2 g).const_mul c).congr ⟨0, fun s _ => (congrFun (eis_smul c (Φ s)) g).symm⟩⟩
theorem EisValueAt.smul (h : EisValueAt V Φ s₀ φ) (c : ℂ) : EisValueAt V (c • Φ) s₀ (c • φ) :=
  ⟨h.1.smul fun _ => c, fun g => ((holValueAt_const c s₀).mul (h.2 g)).congr
    ⟨0, fun s _ => (congrFun (eis_smul c (Φ s)) g).symm⟩⟩
theorem EisCoeffAt.rTr (h : EisCoeffAt V Φ s₀ n φ) (x : GA D (dblSp V)) :
    EisCoeffAt V (fun s => rTr _ x (Φ s)) s₀ n (rTr _ x φ) :=
  ⟨h.1.rTr x, fun g => (h.2 (g * x)).congr ⟨0, fun s _ => (congrFun (eis_rTr x (Φ s)) g).symm⟩⟩
section Holomorphic
variable (h : IsEisFamily V Φ) (ha : ∀ g, AnalyticOnNhd ℂ (eisSer V Φ g) (rightOf (V.rank / 2)))
include h ha
end Holomorphic
section Spherical
variable (hμ : IsHeckeChar D μ) (hI : HasIwasawa D.sp.cm.sig (dblSp V).gram (Khat V a)) (hs : SphConv V a)
variable (hc : ContinuousOn (fun x : ℂ × GA D (dblSp V) => Φ x.1 x.2) (rightOf (V.rank / 2) ×ˢ univ))
  (hl : ∀ s : ℂ, (V.rank : ℝ) / 2 < s.re → Φ s ∈ degPS V a μ s)
include hμ hI hs hc hl
end Spherical
section Flat
variable (hI : HasIwasawa D.sp.cm.sig (dblSp V).gram (Khat V a)) {s₁ : ℂ} (hφ : φ ∈ degPS V a μ s₁)
include hI hφ
end Flat
end Families
section Dbl
variable {m : Measure (GA D V)} {E E' : GA D (dblSp V) → ℂ} {f₁ f₂ f : GA D V → ℂ} {𝓕 : Set (GA D V)}
variable [SigmaFinite m]
variable [m.IsMulLeftInvariant]
end Dbl
section ZetaNonvanishing₂
variable {m : Measure (GA D V)} {Φ : ℂ → GA D (dblSp V) → ℂ} {f₁ f₂ : GA D V → ℂ} {s₀ c c' : ℂ} {n : ℤ}
end ZetaNonvanishing₂
section Euler
open NumberField IsDedekindDomain
variable {K : Type} [Field K] [NumberField K] {T : Set (HeightOneSpectrum (𝓞 K))} {c : LFun.Fam K} {σ : ℝ} {Λ : ℂ → ℂ}
end Euler
example (h0 : V.rank = 0) {Φ : GA D (dblSp V) → ℂ} (h : LeftInv (siegelQ V) Φ) (g : GA D (dblSp V)) :
    EisConv V Φ g ∧ eis V Φ g = Φ g :=
  cosetSum_of_le (fun _ _ => mem_siegelOf.2 ((keepsDiag_iff _).2 fun i => absurd i.2 (by omega))) h g
theorem eis_smul_indicator (V : HSp D) (c : ℂ → ℂ) :
    IsEisFamily V (fun s => c s • indicator (siegelQ V : Set (GA D (dblSp V))) 1) ∧
      ∀ s, eis V (c s • indicator (siegelQ V : Set (GA D (dblSp V))) 1) = c s • indicator (GQ (dblSp V) : Set _) 1 :=
  ⟨IsEisFamily.smul (Φ := fun _ => _) (fun _ _ => ⟨(cosetSum_indicator 1).1, fun g => (cosetSum_indicator g).2.1⟩) c,
    fun s => (eis_smul _ _).trans (congrArg _ (funext fun g => (cosetSum_indicator g).2.2))⟩
example (V : HSp D) (s₀ : ℂ) : ∃ Φ, EisContinues V Φ ∧ EisPoleLE V Φ s₀ 1 ∧
    EisCoeffAt V Φ s₀ (-1) (indicator (GQ (dblSp V) : Set _) 1) ∧ ∀ φ, ¬ EisValueAt V Φ s₀ φ := by
  obtain ⟨h1, h2⟩ := eis_smul_indicator V fun s => (s - s₀)⁻¹
  have h3 : ∀ g, IsMerExt (eisSer V (fun s => (s - s₀)⁻¹ • indicator (siegelQ V : Set (GA D (dblSp V))) 1) g) univ
      fun s => (s - s₀)⁻¹ * indicator (GQ (dblSp V) : Set _) 1 g := fun g =>
    ⟨isRightDomain_univ, fun s _ => by fun_prop, 0, fun s _ => (congrFun (h2 s) g).symm⟩
  have h4 : ∀ z : ℂ, Tendsto (fun s => (s - s₀) ^ 1 * ((s - s₀)⁻¹ * z)) (𝓝[≠] s₀) (𝓝 z) := fun z =>
    tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun s hs => by simp [sub_ne_zero.2 hs])
  refine ⟨_, ⟨h1, fun g => ⟨_, h3 g⟩⟩, ⟨h1, fun g => ((h3 g).isExtAt trivial).poleLE_iff.2 ⟨_, h4 _⟩⟩,
    ⟨h1, fun g => ((h3 g).isExtAt trivial).coeffAt_of_tendsto (h4 _)⟩, fun φ h => ?_⟩
  have h5 := ((tendsto_nhdsWithin_of_tendsto_nhds (s := {s₀}ᶜ) ((continuous_sub_right s₀).pow 1).continuousAt.tendsto).mul
    (((h3 1).isExtAt trivial).holValueAt_iff.1 (h.2 1)))
  simpa [indicator_of_mem (one_mem (GQ (dblSp V)))] using tendsto_nhds_unique h5 (h4 _)
example (m : Measure (GA D V)) [m.IsHaarMeasure] (c c₁ c₂ : ℂ) :
    DblConv V 1 m (fun _ => c) (fun _ => c₁) (fun _ => c₂) ∧
      dblInt V 1 m (fun _ => c) (fun _ => c₁) (fun _ => c₂) = c * conj c₁ * c₂ * (autMeasure V m).real univ ^ 2 := by
  have e : dblIntegrandQ V 1 (fun _ => c) (fun _ => c₁) (fun _ => c₂) = fun _ => c * conj c₁ * c₂ :=
    funext fun _ => by simp [dblIntegrandQ, dblIntegrand]
  refine ⟨⟨fun _ _ _ => rfl, e ▸ integrable_const _⟩, ?_⟩
  rw [dblInt, e, integral_const, ← univ_prod_univ, measureReal_prod_prod, Complex.real_smul]
  push_cast; ring
end GlobalTheory.Eis
end


