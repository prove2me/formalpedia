-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.Cone.kFub_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T13:22:28.547467+00:00
-- url     : https://prove2.me/submissions/450abaac-8c05-4ee1-bc48-aae8aed1d8a6

import Definitions.hex_f4.hex_e3.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_ArchCone
import Definitions.hex_f7.hex_86.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_FubGen
import Definitions.hex_45.hex_45.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_ExtendByZeroOnSubsetApplyCoe
import Theorems.hex_f9.hex_a3.Thm_PositivityTheory_ThKG_Loc_Cone_ua_top
import Theorems.hex_fc.hex_c8.Thm_PositivityTheory_ThKG_Loc_Cone_idem_idem
import Theorems.hex_a7.hex_70.Thm_PositivityTheory_ThKG_Loc_Cone_real_idem
import Theorems.hex_8a.hex_54.Thm_PositivityTheory_ThKG_Loc_Cone_idem_orth
import Theorems.hex_ab.hex_29.Thm_PositivityTheory_ThKG_Loc_Cone_idem_real
import Theorems.hex_f4.hex_12.Thm_PositivityTheory_ThKG_Loc_Cone_at_fin_iff
import Theorems.hex_f7.hex_79.Thm_PositivityTheory_ThKG_Loc_Cone_at_inf_iff
import Theorems.hex_2a.hex_53.Thm_PositivityTheory_ThKG_Loc_Cone_idem_rest
import Theorems.hex_a5.hex_b6.Thm_PositivityTheory_ThKG_Loc_Cone_real_rest
import Theorems.hex_64.hex_1b.Thm_PositivityTheory_ThKG_Loc_Cone_sum_rest
import Theorems.hex_71.hex_27.Thm_PositivityTheory_ThKG_Loc_Cone_real_add_rest
import Theorems.hex_f0.hex_03.Thm_PositivityTheory_ThKG_Loc_Cone_mat_PU
import Theorems.hex_a2.hex_1e.Thm_PositivityTheory_ThKG_Loc_Cone_gd_idem
import Theorems.hex_71.hex_d5.Thm_PositivityTheory_ThKG_Loc_Cone_gd_real
import Theorems.hex_ce.hex_f7.Thm_PositivityTheory_ThKG_Loc_Cone_gd_rest
import Theorems.hex_e9.hex_76.Thm_PositivityTheory_ThKG_Loc_Cone_borelUA
import Theorems.hex_f0.hex_5a.Thm_PositivityTheory_ThKG_Loc_Cone_sysU
import Theorems.hex_52.hex_01.Thm_PositivityTheory_ThKG_Loc_Cone_kAt_eq
import Theorems.hex_0b.hex_ba.Thm_PositivityTheory_ThKG_Loc_Cone_co_U
import Theorems.hex_4f.hex_2a.Thm_PositivityTheory_ThKG_Loc_Cone_stab_compact
import Theorems.hex_bb.hex_28.Thm_PositivityTheory_ThKG_Loc_Cone_extendByZeroOnSubset_apply_coe
import Theorems.hex_6d.hex_57.Thm_PositivityTheory_ThKG_Loc_Cone_extendByZero_restrict_alt
import Theorems.hex_2b.hex_ec.Thm_Formalism_DimensionVariation_extendByZeroOnSubset_apply_coe
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_c7.hex_f3.Thm_GlobalTheory_Doubling_unitFin_ideleAtInf
import Theorems.hex_b6.hex_ae.Thm_GlobalTheory_Doubling_unitFin_ideleAt_self
import Theorems.hex_34.hex_4b.Thm_GlobalTheory_Doubling_unitInf_ideleAt
import Theorems.hex_f3.hex_2d.Thm_GlobalTheory_Doubling_unitInf_ideleAtInf_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_LFun_val_inv
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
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
import Theorems.hex_8f.hex_ef.Thm_PositivityTheory_ThKG_Fub_Split_fub
import Theorems.hex_42.hex_89.Thm_PositivityTheory_ThKG_Fub_Sys_closed
import Theorems.hex_59.hex_66.Thm_PositivityTheory_ThKG_Fub_Sys_good_sum
import Theorems.hex_8d.hex_ba.Thm_PositivityTheory_ThKG_Fub_Sys_prod
import Theorems.hex_90.hex_10.Thm_PositivityTheory_ThKG_Fub_Sys_split
import Theorems.hex_f6.hex_69.Thm_PositivityTheory_ThKG_Fub_exists_haar
import Theorems.hex_4b.hex_a2.Thm_PositivityTheory_ThKG_Fub_transport
import Theorems.hex_ba.hex_da.Thm_PositivityTheory_ThKG_Fub_unitInvariant_one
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.AdelicU.restrictedEquiv_apply
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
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
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Cone
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.ThKG.Fub
attribute [local instance] ae_ring ae_smul ae_t2 ae_lc ae_sc
variable {n : ℕ}
namespace PositivityTheory.ThKG.Loc.Cone
theorem _root_.solution (hS : StabEx) : KFub := by
  classical
  intro F E _ _ _ _ _ σ B n X r s hB hX K m μK hK hm hμ
  haveI := (ua_top (σ := σ) X.J).1
  haveI := (ua_top (σ := σ) X.J).2
  haveI := borelUA (σ := σ) X.J
  have hc := stab_compact hS hB hX hK
  have sy := sysU hK hc
  have ei := kAt_eq K (evI F) real_idem fun _ => at_inf_iff
  have ef := fun v => kAt_eq K (evFin F v) (idem_idem v) fun _ => at_fin_iff
  have e1 : K = part (PU σ X.J) K (realAd F 1 + rest ∅) := by
    rw [real_add_rest]; exact Subgroup.ext fun g => ⟨fun h => ⟨h, Subtype.ext (unitInvariant_one g.1)⟩, fun h => h.1⟩
  have sp := sy.split gd_real (gd_rest ∅) (real_rest ∅)
  obtain ⟨μ', m1, -, m3⟩ := transport e1 _ BorelSpace.measurable_eq μK
  obtain ⟨α, a1, -, a3⟩ := transport ei _ BorelSpace.measurable_eq m.ki
  choose γ g1 g2 g3 using fun v => transport (ef v) _ BorelSpace.measurable_eq (m.kf v)
  have hex := fun T => exists_haar _ (sy.closed (gd_rest T)) Set.univ trivial (co_U hK hc (gd_rest T)).1 (co_U hK hc (gd_rest T)).2
  choose β hβ using hex
  haveI := m1 hμ; haveI := a1 hm.ki; haveI := (hβ ∅).1
  obtain ⟨c, c0, c1, -⟩ := sp.fub μ' α (β ∅)
  refine ⟨fun k => ⟨PU σ X.J _ k, ei ▸ sp.mA _ (e1 ▸ k.2)⟩, fun v k => ⟨PU σ X.J (idem F v) k, (ef v) ▸
    ⟨sy.mK _ (gd_idem v) _ k.2, by show PU σ X.J _ (PU σ X.J _ _) = _; rw [sy.comp _ _ (gd_idem v) (gd_idem v), idem_idem]; rfl⟩⟩,
    c, by exact_mod_cast c0, fun k => ⟨mat_PU real_idem _, fun v => mat_PU (idem_idem v) _⟩, fun T hi h i1 i2 => ?_⟩
  have hu : β T Set.univ = 1 := (hβ T).2
  haveI : IsFiniteMeasure (β T) := ⟨hu.trans_lt ENNReal.one_lt_top⟩
  obtain ⟨p1, p2⟩ := sy.prod (idem F) gd_idem (fun _ _ => idem_orth) (rest T) (gd_rest T) γ
    (fun v => ⟨g1 v (hm.kf v).1, (g2 v Set.univ).trans (hm.kf v).2⟩) (β T) (hβ T) T (fun v => idem_rest)
    (fun T' h => co_U hK hc (sy.good_sum _ gd_idem (fun _ _ => idem_orth) _ (gd_rest T) T' fun v hv => idem_rest (h hv)))
    _ (sum_rest T) (β ∅) (hβ ∅) (fun v => ext0 _ (h v)) (fun _ => 1)
    (fun v hv => (g3 v _).1.2 (by rw [extendByZero_restrict_alt]; exact i2 v hv)) (integrable_const _)
  obtain ⟨q1, q2⟩ := c1 (ext0 _ hi) (fun y => (∏ v ∈ T, ext0 _ (h v) (PU σ X.J (idem F v) y)) * 1) ((a3 _).1.2 (by rw [extendByZero_restrict_alt]; exact i1)) p1
  have hb : ∫ _ : part (PU σ X.J) K (rest T), (1 : ℂ) ∂(β T) = 1 := by
    rw [integral_const, Measure.real, hu]; simp
  rw [p2, hb, (a3 _).2, extendByZero_restrict_alt] at q2
  simp only [fun v => (g3 v (ext0 _ (h v))).2, extendByZero_restrict_alt] at q2
  have hr : ∀ v, idem F v * rest ∅ = idem F v := fun v => by
    rw [rest, Finset.sum_empty, sub_zero, mul_sub, idem_real, mul_one, sub_zero]
  have := m3 fun x => ext0 _ hi (PU σ X.J (realAd F 1) x) *
    ((∏ v ∈ T, ext0 _ (h v) (PU σ X.J (idem F v) (PU σ X.J (rest ∅) x))) * 1)
  rw [this.1] at q1
  rw [this.2] at q2
  simp only [fun v x => sy.comp _ _ (gd_idem v) (gd_rest ∅) x, hr, mul_one] at q1 q2
  simp only [← extendByZeroOnSubset_apply_coe hi, ← fun v => extendByZeroOnSubset_apply_coe (h v)]
  refine ⟨q1, q2.trans ?_⟩
  simp only [extendByZeroOnSubset_apply_coe]; ring
end PositivityTheory.ThKG.Loc.Cone
