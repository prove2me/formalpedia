-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.AmpDDPf.CC.cell_convergence
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T20:44:39.327065+00:00
-- url     : https://prove2.me/submissions/d8f8825b-0a27-4756-abe5-78f85ae3fa90

import Definitions.hex_3f.hex_68.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CompactCellConvergence_GrowthSide
import Definitions.hex_48.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CompactCellConvergence_CellConvergence
import Theorems.hex_d7.hex_d2.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_CC_gProxy_meas
import Theorems.hex_b1.hex_cd.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_CC_gProxy_eq
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_d0.hex_0e.Thm_Formalism_LogVandermondeBounds_StandardLattice_pair_bound
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_7b.hex_29.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_prod
import Theorems.hex_cb.hex_55.Thm_Formalism_MainNotions_LevelRaisingOperators_CommF_congr
import Theorems.hex_33.hex_83.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_congr
import Theorems.hex_20.hex_5b.Thm_Formalism_MainNotions_LevelRaisingOperators_LogD_prod
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_d5.hex_ad.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_CC_at_mset
import Theorems.hex_39.hex_18.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_CC_at_pos
import Theorems.hex_70.hex_62.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_CC_et_closed
import Theorems.hex_85.hex_b0.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_CC_et_equiv
import Theorems.hex_8c.hex_28.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_CC_good_stabAct
import Theorems.hex_9c.hex_72.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_CC_growth_side
import Theorems.hex_26.hex_a6.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_CC_nu_bad
import Theorems.hex_60.hex_bf.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_CC_orbit_identity
import Theorems.hex_5e.hex_e4.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_CC_pairMaj_inv
import Theorems.hex_0c.hex_3f.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_CC_pairMeas_bad
import Theorems.hex_73.hex_7c.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_CC_pair_bound
import Theorems.hex_1a.hex_49.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_CC_sfin_muN
import Theorems.hex_65.hex_1b.Thm_Formalism_MainNotions_S_Pv_AmpDDPf_haarR_bi
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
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
import Theorems.hex_76.hex_02.Thm_P2M_Formalism_MainNotions_BridgeLemma__frSR_congr_0d15b37ffd01
import Theorems.hex_55.hex_7d.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdHom_comp_e56caf253ac3
import Theorems.hex_a8.hex_91.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdNice_comp_05c907947cd1
import Theorems.hex_f2.hex_83.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdPin_comp_f04e52f7cbd6
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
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
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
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
attribute [local simp] Formalism.L2.S.ptEquiv_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_cast
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_last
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
attribute [local simp] PI.QnWCellW.cN_val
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
open MeasureTheory Matrix
open scoped ENNReal
noncomputable section
namespace Formalism.MainNotions.S.Pv.AmpDDPf.CC
open Formalism.QuantumDeterminants Formalism.MainNotions.S
variable {k r : ℕ}
private theorem gProxy_nonneg (γ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) (b : ℝ) (x : PairSp k r) :
    0 ≤ gProxy γ b x := by
  unfold gProxy
  apply Real.rpow_nonneg
  unfold Formalism.FourierDecayAlt.B.gN
  exact Real.sqrt_nonneg _
end Formalism.MainNotions.S.Pv.AmpDDPf.CC
end
end

set_option autoImplicit false
open MeasureTheory Matrix
open scoped ENNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.AmpDDPf Formalism.MainNotions.S.Pv.AmpDDPf.CC
open Formalism.QuantumDeterminants Formalism.MainNotions.S
variable {k r : ℕ}
namespace Formalism.MainNotions.S.Pv.AmpDDPf.CC
theorem _root_.solution : Formalism.MainNotions.S.Pv.AmpDD.CellConv := by
  intro k r L h μG γ μR νR ν hκ hgap hcell hdata hmono
  obtain ⟨hUH, hGf, -, -, hHaar, hOrb, -⟩ := hdata
  have hk : 1 ≤ k := hgap.1
  have hStd : FourierDecayAlt.C2.Std k r L.z L.z' := ⟨hk, L.hz, L.hz'⟩
  have hPos : FourierDecayAlt.C2.PosPt k r L.z L.z' γ := ⟨hUH, hGf⟩
  have hAG : 0 ≤ FourierDecayAlt.ThreeDimData.AG k r := by unfold FourierDecayAlt.ThreeDimData.AG; positivity
  have hAS : 0 ≤ FourierDecayAlt.ThreeDimData.AS k r := by
    unfold FourierDecayAlt.ThreeDimData.AS FourierDecayAlt.ThreeDimData.dN
    have e : (r:ℝ) * ((r:ℝ) - 1) + 2 * r * (k + 1) + r ^ 2 = 2 * r ^ 2 + r + 2 * r * k := by ring
    rw [e]
    positivity
  have hR : (0:ℝ) < 10 * ((r:ℝ) + 1) ^ 2 := by positivity
  set b : ℝ := 10 * ((r:ℝ) + 1) ^ 2 * FourierDecayAlt.ThreeDimData.AG k r + 1 with hb
  have hb0 : 0 ≤ b := by positivity
  set β : ℝ := b / (2 * ((5 * (r + 1) ^ 2 : ℕ) : ℝ)) with hβdef
  have hβ : FourierDecayAlt.ThreeDimData.AG k r < β := by
    have e : (2 * ((5 * (r + 1) ^ 2 : ℕ) : ℝ)) = 10 * ((r:ℝ) + 1) ^ 2 := by push_cast; ring
    rw [hβdef, e, lt_div_iff₀ hR, hb]
    linarith
  refine ⟨b, hb0, ?_, ?_⟩
  · unfold Formalism.MainNotions.S.Pv.AmpDD.GapCell at hcell
    have h1 : 0 ≤ ((r:ℝ) + 1) ^ 2 * FourierDecayAlt.ThreeDimData.AS k r := by positivity
    nlinarith
  have hgN : ∀ M : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ, 0 ≤ FourierDecayAlt.B.gN M := by
    intro M
    unfold FourierDecayAlt.B.gN
    exact Real.sqrt_nonneg _
  have hHaarC := Formalism.MainNotions.S.Pv.AmpDDPf.haarR_bi k r hk L γ μR hUH hmono hHaar
  obtain ⟨hσ, hne, hconc, -⟩ := hHaar
  obtain ⟨T, hT⟩ := at_pos (γ := γ) hne hconc
  set T' : ℝ := (T:ℝ) + 1 with hT'
  have hT1 : 1 ≤ T' := by
    have := (Nat.cast_nonneg T : (0:ℝ) ≤ T)
    linarith
  have hsub : AT γ (T:ℝ) ⊆ AT γ T' := by
    intro y hy
    exact ⟨hy.1, by linarith [hy.2]⟩
  have hAT : μR (AT γ T') ≠ 0 := fun h0 => hT (measure_mono_null hsub h0)
  obtain ⟨K, hK, hKb⟩ := pair_bound L hStd hPos hmono T' hT1 b hb0
  obtain ⟨ρh, hρh⟩ := et_equiv L hStd hPos hmono T'
  set F : PairSp k r → ℝ≥0∞ := fun x => ENNReal.ofReal (gProxy γ b x) with hFdef
  have hFm : Measurable F := ENNReal.measurable_ofReal.comp (gProxy_meas γ b)
  have hFinv : ∀ x, Good L x → ∀ a ∈ RStab k r γ, F (stabAct γ a x) = F x := by
    intro x hx a ha
    simp only [hFdef]
    rw [gProxy_eq L γ b ((good_stabAct L ha x).2 hx), gProxy_eq L γ b hx, pairMaj_inv L hUH b hx ha]
  have hETm : MeasurableSet (ET L.z L.z' γ T') := (et_closed L.z L.z' hStd.2.1 hUH T').measurableSet
  have hid := orbit_identity L hHaarC hconc hne hOrb F hFm hFinv _ hETm _ (at_mset hUH T') ρh hρh
  set f1 : Mt k r × Mt k r → ℝ≥0∞ := fun p => ENNReal.ofReal (FourierDecayAlt.B.gN (of p.2 * of p.1) ^ (-β)) with hf1
  have hf1m : Measurable f1 := by
    apply Measurable.ennreal_ofReal
    apply Measurable.pow_const
    apply Continuous.measurable
    unfold FourierDecayAlt.B.gN
    fun_prop
  have hGood : ∀ᵐ x ∂pairMeas L, Good L x := ae_iff.2 (pairMeas_bad L)
  have hle : ∀ᵐ x ∂pairMeas L, F x * (ET L.z L.z' γ T').indicator 1 x.1.2 ≤ ENNReal.ofReal K * (f1 x.1 * f1 x.2) := by
    filter_upwards [hGood] with x hx
    by_cases hm : x.1.2 ∈ ET L.z L.z' γ T'
    · rw [Set.indicator_of_mem hm, Pi.one_apply, mul_one]
      simp only [hFdef, hf1]
      rw [gProxy_eq L γ b hx, ← ENNReal.ofReal_mul (Real.rpow_nonneg (hgN _) _), ← ENNReal.ofReal_mul hK.le]
      exact ENNReal.ofReal_le_ofReal (hKb x hx hm)
    · simp [hm]
  haveI := sfin_muN L
  haveI : SigmaFinite L.μW := L.hμW.1.1
  haveI : SigmaFinite L.μW' := L.hμW'.1.1
  have hfin : ∀ {z : Fin (2 * r + k + 1) → ℂ} {μW : Measure (Mt k r)}, inWb k r z → 0 < Tz k r z →
      IsHaarOn (UWset k r z) μW → μW Set.univ = 1 → ∫⁻ p, f1 p ∂(μW.prod L.μN) < ∞ := by
    intro z μW h1 h2 h3 h4
    by_cases hκ0 : L.κN = 0
    · simp [LocBessel.μN, haarLie, hκ0]
    · exact growth_side h1 h2 h3 h4 hκ0 hκ hβ
  have hLHS : ∫⁻ x, F x * (ET L.z L.z' γ T').indicator 1 x.1.2 ∂pairMeas L < ∞ := by
    refine (lintegral_mono_ae hle).trans_lt ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    unfold pairMeas
    rw [lintegral_prod_mul hf1m.aemeasurable hf1m.aemeasurable]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top (hfin L.hz.1 L.hz.2 L.hμW.1 L.hμW.2) (hfin L.hz'.1 L.hz'.2 L.hμW'.1 L.hμW'.2))
  have hFν : ∫⁻ x, F x ∂ν < ∞ := by
    rw [hid] at hLHS
    by_contra hc
    rw [not_lt, top_le_iff] at hc
    rw [hc, ENNReal.mul_top hAT] at hLHS
    exact lt_irrefl _ hLHS
  have hae : gProxy γ b =ᵐ[ν] Formalism.MainNotions.S.Pv.AmpDD.pairMaj γ b := by
    filter_upwards [ae_iff.2 (nu_bad L hne hconc hOrb)] with x hx
    exact gProxy_eq L γ b hx
  have hint : Integrable (gProxy γ b) ν := by
    refine ⟨(gProxy_meas γ b).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (gProxy_nonneg γ b))]
    exact hFν
  exact hint.congr hae
end Formalism.MainNotions.S.Pv.AmpDDPf.CC
