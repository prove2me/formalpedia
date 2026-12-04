-- Prove2me | solution 1 for GlobalTheory.LagrInvForm.proportional
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:03:41.035988+00:00
-- url     : https://prove2.me/submissions/fcb162bc-d877-476a-b9d5-d0b216e77449

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_53.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousAtPlace
import Definitions.hex_65.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerOperatorHeisenbergInnerPreserving
import Definitions.hex_64.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchwartzBruhatLinearFunctional
import Definitions.hex_11.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianInvariantFormsProportionalFinitePlace
import Theorems.hex_6a.hex_30.Thm_GlobalTheory_LagrInvForm_exists_coord
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_b7.hex_3f.Thm_GlobalTheory_AdelicU_ModerateGrowth_mul_left
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_f9.hex_3f.Thm_GlobalTheory_CoinvSB_coinvariants
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_92.hex_4d.Thm_GlobalTheory_LFun_IsParamVec_ne_zero
import Theorems.hex_b5.hex_55.Thm_GlobalTheory_LFun_UnrAt_mul
import Theorems.hex_9c.hex_35.Thm_GlobalTheory_LFun_val_inv
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_be.hex_bc.Thm_GlobalTheory_SelfDualGenus_exists_coord
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_24.hex_f8.Thm_GlobalTheory_SplitFlip_CondLE_mul
import Theorems.hex_55.hex_56.Thm_GlobalTheory_SplitHecke_GInt_mul
import Theorems.hex_ed.hex_4f.Thm_GlobalTheory_SplitHecke_IntM_add
import Theorems.hex_ac.hex_8d.Thm_GlobalTheory_SplitHecke_IntM_mul
import Theorems.hex_7a.hex_7e.Thm_GlobalTheory_StepData_IntM_add
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul
import Theorems.hex_a0.hex_f6.Thm_GlobalTheory_StepData_IntM_neg
import Theorems.hex_a2.hex_e0.Thm_GlobalTheory_StepData_MaxM_add
import Theorems.hex_98.hex_37.Thm_GlobalTheory_StepData_MaxM_neg
import Theorems.hex_03.hex_0a.Thm_GlobalTheory_StepData_TypeDatum_isCompact
import Theorems.hex_ed.hex_6a.Thm_GlobalTheory_norm_addChar_nonarch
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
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


section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped Matrix GlobalTheory.VacAny
noncomputable section
namespace GlobalTheory.LagrInvForm
open MeasureTheory
private theorem lc_lemma {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (ψ : AddChar k ℂ) (hψ : Continuous ψ) : IsLocallyConstant ψ := by
  have hU : {h : k | ‖ψ h - 1‖ < 1 / 2} ∈ nhds (0 : k) := by
    have hc : Continuous fun h => ‖ψ h - 1‖ := by fun_prop
    exact (isOpen_lt hc continuous_const).mem_nhds (by simp)
  obtain ⟨γ, hγ⟩ := IsValuativeTopology.mem_nhds_iff.mp hU
  have hsub : ∀ z, ValuativeRel.valuation k z < γ → ‖ψ z - 1‖ < 1 / 2 := fun z hz => by
    have := hγ ⟨z, hz, zero_add z⟩
    exact this
  have hnsm : ∀ z, ValuativeRel.valuation k z < γ → ∀ n : ℕ, ValuativeRel.valuation k (n • z) < γ := by
    intro z hz n
    induction n with
    | zero =>
      rw [zero_smul, map_zero]
      exact zero_lt_iff.mpr γ.ne_zero
    | succ n ih =>
      rw [succ_nsmul]
      exact (ValuativeRel.valuation k).map_add_lt ih hz
  have hker : ∀ h, ValuativeRel.valuation k h < γ → ψ h = 1 := by
    intro h hh
    by_contra hne
    have hn : ∀ n : ℕ, ‖ψ h ^ n - 1‖ < 1 / 2 := fun n => by
      have := hsub _ (hnsm h hh n)
      rwa [AddChar.map_nsmul_eq_pow] at this
    have hz : ‖ψ h‖ = 1 := GlobalTheory.norm_addChar_nonarch ψ hψ h
    have hd : 0 < ‖ψ h - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    obtain ⟨N, hN⟩ := exists_nat_gt (4 / ‖ψ h - 1‖)
    have hNpos : 0 < N := by
      have : (0:ℝ) < N := lt_trans (by positivity) hN
      exact_mod_cast this
    have hre : ∀ i : ℕ, (1:ℝ) / 2 < (ψ h ^ i).re := fun i => by
      have h1 := hn i
      have h2 := Complex.abs_re_le_norm (ψ h ^ i - 1)
      have h3 : (ψ h ^ i - 1).re = (ψ h ^ i).re - 1 := by simp
      rw [h3] at h2
      have h4 := (abs_le.mp h2).1
      linarith
    have hsum_re : (N:ℝ) / 2 < (∑ i ∈ Finset.range N, ψ h ^ i).re := by
      rw [Complex.re_sum]
      have := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hNpos.ne') (fun i _ => hre i)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
      linarith
    have hbound : ‖∑ i ∈ Finset.range N, ψ h ^ i‖ ≤ 2 / ‖ψ h - 1‖ := by
      rw [geom_sum_eq hne N, norm_div]
      gcongr
      calc ‖ψ h ^ N - 1‖ ≤ ‖ψ h ^ N‖ + ‖(1:ℂ)‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_pow, hz]; norm_num
    have hre_le := Complex.re_le_norm (∑ i ∈ Finset.range N, ψ h ^ i)
    have e1 : 2 / ‖ψ h - 1‖ = (4 / ‖ψ h - 1‖) / 2 := by ring
    linarith
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  apply IsValuativeTopology.mem_nhds_iff.mpr
  refine ⟨γ, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  show ψ (x + z) = ψ x
  rw [AddChar.map_add_eq_mul, hker z hz, mul_one]
private theorem isLocallyConstant_hasCompactSupport_comp_linearEquiv {k : Type} [Field k] [TopologicalSpace k] [IsTopologicalRing k]
    {A B : Type} [AddCommGroup A] [Module k A] [TopologicalSpace A] [IsModuleTopology k A]
    [ContinuousAdd A] [ContinuousSMul k A]
    [AddCommGroup B] [Module k B] [TopologicalSpace B] [IsModuleTopology k B] [ContinuousAdd B] [ContinuousSMul k B]
    (G : A ≃ₗ[k] B) (φ : B → ℂ) (hφ : IsLocallyConstant φ ∧ HasCompactSupport φ) :
    IsLocallyConstant (fun a => φ (G a)) ∧ HasCompactSupport (fun a => φ (G a)) := by
  have h1 : Continuous G := IsModuleTopology.continuous_of_linearMap G.toLinearMap
  have h2 : Continuous G.symm := IsModuleTopology.continuous_of_linearMap G.symm.toLinearMap
  let H : A ≃ₜ B := { toEquiv := G.toEquiv, continuous_toFun := h1, continuous_invFun := h2 }
  exact ⟨hφ.1.comp_continuous h1, hφ.2.comp_homeomorph H⟩
private theorem isLocallyConstant_hasCompactSupport_mul_left {A : Type} [TopologicalSpace A] (g : A → ℂ) (hg : IsLocallyConstant g) (φ : A → ℂ)
    (hφ : IsLocallyConstant φ ∧ HasCompactSupport φ) :
    IsLocallyConstant (fun a => g a * φ a) ∧ HasCompactSupport (fun a => g a * φ a) :=
  ⟨hg.mul hφ.1, hφ.2.mul_left⟩
private theorem isLocallyConstant_hasCompactSupport_schr {k : Type} [Field k] [TopologicalSpace k] [IsTopologicalRing k] [Invertible (2 : k)]
    (ψ : AddChar k ℂ) (hψ : IsLocallyConstant ψ) {κ : Type} [Fintype κ] (w : (κ → k) × (κ → k))
    (φ : (κ → k) → ℂ) (hφ : IsLocallyConstant φ ∧ HasCompactSupport φ) :
    IsLocallyConstant (schr ψ w φ) ∧ HasCompactSupport (schr ψ w φ) := by
  have hg : Continuous fun x : κ → k => x ⬝ᵥ w.2 + ⅟(2 : k) * (w.1 ⬝ᵥ w.2) :=
    (continuous_id.dotProduct continuous_const).add continuous_const
  exact isLocallyConstant_hasCompactSupport_mul_left _ (hψ.comp_continuous hg) _
    ⟨hφ.1.comp_continuous (continuous_id.add continuous_const), hφ.2.comp_homeomorph (Homeomorph.addRight w.1)⟩
end GlobalTheory.LagrInvForm
end
end

set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped Matrix GlobalTheory.VacAny
noncomputable section
open GlobalTheory GlobalTheory.LagrInvForm
open MeasureTheory
namespace GlobalTheory.LagrInvForm
theorem _root_.solution (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Invertible (2 : k)] (ψ : AddChar k ℂ) (hψ : Continuous ψ) (hψ1 : ψ ≠ 1)
    (κ : Type) [Fintype κ] (Λ : Submodule k ((κ → k) × (κ → k)))
    (hiso : ∀ a ∈ Λ, ∀ b ∈ Λ, a.1 ⬝ᵥ b.2 = b.1 ⬝ᵥ a.2) (hdim : Module.finrank k Λ = Fintype.card κ)
    (l₁ l₂ : ((κ → k) → ℂ) →ₗ[ℂ] ℂ)
    (h₁ : ∀ w ∈ Λ, ∀ φ ∈ SB (κ → k), l₁ (schr ψ w φ) = l₁ φ)
    (h₂ : ∀ w ∈ Λ, ∀ φ ∈ SB (κ → k), l₂ (schr ψ w φ) = l₂ φ)
    (hne : ∃ φ ∈ SB (κ → k), l₂ φ ≠ 0) : ∃ c : ℂ, ∀ φ ∈ SB (κ → k), l₁ φ = c * l₂ φ := by
  classical
  letI : MeasurableSpace k := borel k
  haveI : BorelSpace k := ⟨rfl⟩
  obtain ⟨n, m, e, s, hs, hb⟩ := exists_coord Λ hiso hdim
  have hlc : IsLocallyConstant ψ := lc_lemma ψ hψ
  have hn1 : ∀ t, ‖ψ t‖ = 1 := GlobalTheory.norm_addChar_nonarch ψ hψ
  have hce : Continuous e := IsModuleTopology.continuous_of_linearMap e.toLinearMap
  have hcs : Continuous s := IsModuleTopology.continuous_of_linearMap s
  let q : (Fin m → k) → k := fun z => ⅟(2 : k) * (e (0, z) ⬝ᵥ s z)
  have hq : Continuous q :=
    continuous_const.mul ((hce.comp (continuous_const.prodMk continuous_id)).dotProduct hcs)
  have hsym : ∀ z a, e (0, a) ⬝ᵥ s z = e (0, z) ⬝ᵥ s a := fun z a => hiso _ (hs a) _ (hs z)
  let G : (κ → k) ≃ₗ[k] ((Fin 0 → k) × (Fin n → k) × (Fin m → k)) :=
    (LinearEquiv.uniqueProd.trans e).symm
  have hGe : ∀ p, G (e p) = (0, p) := fun p => by
    rw [LinearEquiv.symm_apply_eq]
    simp [LinearEquiv.uniqueProd]
  let Tinv : (((Fin 0 → k) × (Fin n → k) × (Fin m → k)) → ℂ) →ₗ[ℂ] ((κ → k) → ℂ) :=
    { toFun := fun Φ x => ψ (-q (e.symm x).2) * Φ (G x)
      map_add' := fun Φ Ψ => by funext x; simp [mul_add]
      map_smul' := fun c Φ => by funext x; simp; ring }
  let Tf : ((κ → k) → ℂ) → (((Fin 0 → k) × (Fin n → k) × (Fin m → k)) → ℂ) :=
    fun φ p => ψ (q p.2.2) * φ (G.symm p)
  have hTT : ∀ φ, Tinv (Tf φ) = φ := fun φ => by
    funext x
    obtain ⟨p, rfl⟩ := e.surjective x
    simp only [Tinv, Tf, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.symm_apply_apply, hGe]
    rw [← mul_assoc, ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one, one_mul]
    congr 1
  have hTf : ∀ φ ∈ SB (κ → k), Tf φ ∈ GlobalTheory.SplitWeil.SB ((Fin 0 → k) × (Fin n → k) × (Fin m → k)) :=
    fun φ hφ => isLocallyConstant_hasCompactSupport_mul_left (fun p : (Fin 0 → k) × (Fin n → k) × (Fin m → k) => ψ (q p.2.2))
      (hlc.comp_continuous (hq.comp (continuous_snd.comp continuous_snd))) _ (isLocallyConstant_hasCompactSupport_comp_linearEquiv G.symm φ hφ)
  have hTinv : ∀ Φ ∈ GlobalTheory.SplitWeil.SB ((Fin 0 → k) × (Fin n → k) × (Fin m → k)), Tinv Φ ∈ SB (κ → k) :=
    fun Φ hΦ => isLocallyConstant_hasCompactSupport_mul_left (fun x : κ → k => ψ (-q (e.symm x).2))
      (hlc.comp_continuous (hq.comp (continuous_snd.comp
        (IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap))).neg) _ (isLocallyConstant_hasCompactSupport_comp_linearEquiv G Φ hΦ)
  let ψc : AddChar k Circle :=
    { toFun := fun t => (⟨ψ t, by
        show ψ t ∈ Metric.sphere (0 : ℂ) 1
        rw [mem_sphere_zero_iff_norm]; exact hn1 t⟩ : Submonoid.unitSphere ℂ)
      map_zero_eq_one' := Subtype.ext (by show ψ 0 = 1; exact AddChar.map_zero_eq_one ψ)
      map_add_eq_mul' := fun a b => Subtype.ext (by show ψ (a + b) = ψ a * ψ b; exact AddChar.map_add_eq_mul ψ a b) }
  have hψc : ∀ t, (ψc t : ℂ) = ψ t := fun t => rfl
  have hψcc : Continuous ψc := Continuous.subtype_mk hψ _
  have hψc1 : ψc ≠ 1 := by
    intro h
    apply hψ1
    ext t
    have := congrArg (fun c : AddChar k Circle => (c t : ℂ)) h
    simpa [hψc] using this
  let ν : Measure k := Measure.addHaar
  have key : ∀ l : ((κ → k) → ℂ) →ₗ[ℂ] ℂ, (∀ w ∈ Λ, ∀ φ ∈ SB (κ → k), l (schr ψ w φ) = l φ) →
      ∃ c : ℂ, ∀ φ ∈ SB (κ → k), l φ = c * ∫ a, Tf φ (0, 0, a) ∂(Measure.pi fun _ => ν) := by
    intro l hl
    let L : GlobalTheory.SplitWeil.SB ((Fin 0 → k) × (Fin n → k) × (Fin m → k)) →ₗ[ℂ] ℂ :=
      (l.comp Tinv).comp (GlobalTheory.SplitWeil.SB _).subtype
    have hc1 : ∀ (b : Fin n → k) (Φ Φ' : GlobalTheory.SplitWeil.SB ((Fin 0 → k) × (Fin n → k) × (Fin m → k))),
        (∀ x, Φ'.1 x = (ψc (b ⬝ᵥ x.2.1) : ℂ) * Φ.1 x) → L Φ' = L Φ := by
      intro b Φ Φ' hΦ
      obtain ⟨b', hb'Λ, hb'⟩ := hb b
      have hmem := hTinv Φ.1 Φ.2
      have h1 : Tinv Φ'.1 = schr ψ (0, b') (Tinv Φ.1) := by
        funext x
        show ψ (-q (e.symm x).2) * Φ'.1 (G x) = ψ (x ⬝ᵥ b' + ⅟(2 : k) * ((0 : κ → k) ⬝ᵥ b')) *
          (ψ (-q (e.symm (x + 0)).2) * Φ.1 (G (x + 0)))
        rw [hΦ, hψc, add_zero, zero_dotProduct, mul_zero, add_zero, hb' x]
        obtain ⟨p, rfl⟩ := e.surjective x
        rw [hGe, LinearEquiv.symm_apply_apply]
        dsimp only
        ring
      show l (Tinv Φ'.1) = l (Tinv Φ.1)
      rw [h1]
      exact hl _ hb'Λ _ hmem
    have hc2 : ∀ (a : Fin m → k) (Φ Φ' : GlobalTheory.SplitWeil.SB ((Fin 0 → k) × (Fin n → k) × (Fin m → k))),
        (∀ x, Φ'.1 x = Φ.1 (x + (0, 0, a))) → L Φ' = L Φ := by
      intro a Φ Φ' hΦ
      let f' : (Fin n → k) →ₗ[k] k :=
        { toFun := fun y => e (y, 0) ⬝ᵥ s a
          map_add' := fun y y' => by
            rw [← add_dotProduct, ← map_add, Prod.mk_add_mk, add_zero]
          map_smul' := fun c y => by
            simp only [RingHom.id_apply, smul_eq_mul]
            rw [← smul_eq_mul, ← smul_dotProduct, ← map_smul, Prod.smul_mk, smul_zero] }
      let β : Fin n → k := fun i => f' (fun j => if i = j then 1 else 0)
      have hβ : ∀ y, β ⬝ᵥ y = e (y, 0) ⬝ᵥ s a := fun y => by
        have h0 := LinearMap.pi_apply_eq_sum_univ f' y
        rw [dotProduct_comm]
        show ∑ i, y i * β i = f' y
        rw [h0]
        simp only [smul_eq_mul]
        try rfl
      obtain ⟨b', hb'Λ, hb'⟩ := hb (-β)
      have hmem := hTinv Φ.1 Φ.2
      have hmem2 : schr ψ (e (0, a), s a) (Tinv Φ.1) ∈ SB (κ → k) := isLocallyConstant_hasCompactSupport_schr ψ hlc _ _ hmem
      have h1 : Tinv Φ'.1 = schr ψ (0, b') (schr ψ (e (0, a), s a) (Tinv Φ.1)) := by
        funext x
        obtain ⟨⟨y, z⟩, rfl⟩ := e.surjective x
        have hx : e (y, z) + e (0, a) = e (y, z + a) := by rw [← map_add]; simp
        have hphase : -(β ⬝ᵥ y) + (e (y, z) ⬝ᵥ s a + ⅟(2 : k) * (e (0, a) ⬝ᵥ s a)) + -q (z + a) = -q z := by
          have h1 : e (y, z) = e (y, 0) + e (0, z) := by rw [← map_add]; simp
          have h2 : e (0, z + a) = e (0, z) + e (0, a) := by rw [← map_add]; simp
          have h3 := hsym z a
          have h4 : ⅟(2 : k) + ⅟(2 : k) = 1 := invOf_two_add_invOf_two
          simp only [q, hβ, h1, h2, map_add, add_dotProduct, dotProduct_add]
          linear_combination (-⅟(2 : k)) * h3 - (e (0, z) ⬝ᵥ s a) * h4
        have e1 : Tinv Φ'.1 (e (y, z)) = ψ (-q z) * Φ.1 ((0, y, z) + (0, 0, a)) := by
          simp only [Tinv, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.symm_apply_apply, hGe, hΦ]
        have e2 : schr ψ (0, b') (schr ψ (e (0, a), s a) (Tinv Φ.1)) (e (y, z)) =
            ψ (-(β ⬝ᵥ y)) * (ψ (e (y, z) ⬝ᵥ s a + ⅟(2 : k) * (e (0, a) ⬝ᵥ s a)) *
              (ψ (-q (z + a)) * Φ.1 (0, y, z + a))) := by
          show ψ (e (y, z) ⬝ᵥ b' + ⅟(2 : k) * ((0 : κ → k) ⬝ᵥ b')) *
            (ψ ((e (y, z) + 0) ⬝ᵥ s a + ⅟(2 : k) * (e (0, a) ⬝ᵥ s a)) *
              (ψ (-q (e.symm (e (y, z) + 0 + e (0, a))).2) * Φ.1 (G (e (y, z) + 0 + e (0, a))))) = _
          rw [add_zero, zero_dotProduct, mul_zero, add_zero, hb', LinearEquiv.symm_apply_apply, neg_dotProduct, hx, hGe,
            LinearEquiv.symm_apply_apply]
          try dsimp only
          try rfl
        rw [e1, e2, ← mul_assoc, ← mul_assoc, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, hphase]
        simp
      show l (Tinv Φ'.1) = l (Tinv Φ.1)
      rw [h1, hl _ hb'Λ _ hmem2, hl _ (hs a) _ hmem]
    obtain ⟨l₀, hl₀, -⟩ := GlobalTheory.CoinvSB.coinvariants k ψc ν hψcc hψc1 inferInstance (Fin 0) (Fin n) (Fin m) ℂ L hc1 hc2
    let one : GlobalTheory.SplitWeil.SB (Fin 0 → k) := ⟨fun _ => 1, IsLocallyConstant.const 1, (Set.toFinite _).isCompact⟩
    refine ⟨l₀ one, fun φ hφ => ?_⟩
    obtain ⟨Ψ, hΨ, hLΨ⟩ := hl₀ ⟨Tf φ, hTf φ hφ⟩
    have hΨ1 : Ψ = (Ψ.1 0) • one := by
      ext x
      simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, one, mul_one]
      rw [Subsingleton.elim x 0]
    have hl : l φ = L ⟨Tf φ, hTf φ hφ⟩ := by
      show l φ = l (Tinv (Tf φ))
      rw [hTT]
    rw [hl, hLΨ, hΨ1, map_smul, smul_eq_mul, hΨ 0, mul_comm]
  obtain ⟨c₁, hc₁⟩ := key l₁ h₁
  obtain ⟨c₂, hc₂⟩ := key l₂ h₂
  obtain ⟨φ₀, hφ₀, hne0⟩ := hne
  have hc2ne : c₂ ≠ 0 := by
    intro h
    apply hne0
    rw [hc₂ φ₀ hφ₀, h, zero_mul]
  refine ⟨c₁ / c₂, fun φ hφ => ?_⟩
  rw [hc₁ φ hφ, hc₂ φ hφ, ← mul_assoc, div_mul_cancel₀ c₁ hc2ne]
end GlobalTheory.LagrInvForm
