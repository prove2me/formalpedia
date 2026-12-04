-- Prove2me | solution 1 for CompanionTheory.Lime.T3.lipschitz_estimate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T14:59:48.219487+00:00
-- url     : https://prove2.me/submissions/a817fe13-fc03-4ca9-9737-4a09ebf48b4e

import Definitions.hex_2b.hex_20.Def_Development_WeilBound_CoreStatements_OrbitDecayEstimates_CurveDerivativeDecay_DerivativeUpperBound
import Definitions.hex_63.hex_cf.Def_Development_WeilBound_CoreStatements_OrbitDecayEstimates_CurveDerivativeDecay_LipschitzEstimate
import Theorems.hex_a3.hex_9b.Thm_CompanionTheory_Lime_T3_exists_onePar
import Theorems.hex_83.hex_9f.Thm_CompanionTheory_Lime_T3_deriv_conj
import Theorems.hex_46.hex_4a.Thm_CompanionTheory_Lime_T3_coef_interp
import Theorems.hex_dd.hex_a8.Thm_CompanionTheory_Lime_T3_dec_conj
import Theorems.hex_7f.hex_75.Thm_CompanionTheory_Lime_T3_dec_low
import Theorems.hex_69.hex_46.Thm_CompanionTheory_Lime_T3_eq_zero_of_hs
import Theorems.hex_e3.hex_49.Thm_CompanionTheory_Lime_T3_hs_block
import Theorems.hex_ab.hex_23.Thm_CompanionTheory_Lime_T3_hs_smul
import Theorems.hex_14.hex_68.Thm_CompanionTheory_Lime_T3_inner_move
import Theorems.hex_45.hex_d5.Thm_CompanionTheory_Lime_T3_le_four_mul
import Theorems.hex_61.hex_92.Thm_CompanionTheory_Lime_T3_lint_le
import Theorems.hex_23.hex_3b.Thm_CompanionTheory_Lime_T3_low_bounds
import Theorems.hex_88.hex_f3.Thm_CompanionTheory_Lime_T3_nG_inv
import Theorems.hex_f0.hex_2c.Thm_CompanionTheory_Lime_T3_nG_le_embG
import Theorems.hex_e6.hex_20.Thm_CompanionTheory_Lime_T3_nG_mul
import Theorems.hex_63.hex_ec.Thm_CompanionTheory_Lime_T3_nG_sq
import Theorems.hex_77.hex_a0.Thm_CompanionTheory_Lime_T3_one_le_hsG
import Theorems.hex_04.hex_2c.Thm_CompanionTheory_Lime_T3_one_le_nG
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_9d.hex_da.Thm_Formalism_REAL_continuous_coeMatrix
import Theorems.hex_d0.hex_2b.Thm_Formalism_REAL_continuous_hs_real_place_taylor
import Theorems.hex_84.hex_23.Thm_Formalism_REAL_sqrt_frobenius_mul_le
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_7f.hex_1e.Thm_GlobalTheory_SmVec_word_cons
import Theorems.hex_5f.hex_1a.Thm_GlobalTheory_SmVec_word_nil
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
import Theorems.hex_e8.hex_f5.Thm_PI_UnitaryGroupMassFormula_PolyCoef_IsPD_mul
import Theorems.hex_6e.hex_fd.Thm_PI_UnitaryGroupMassFormula_PolyCoef_Sep_mul
import Theorems.hex_68.hex_71.Thm_ReciprocityTheory_ChartRestriction_DS_S7_hs_exp_leVG
import Theorems.hex_b8.hex_f6.Thm_ReciprocityTheory_ChartRestriction_DS_prFst_apply
import Theorems.hex_93.hex_2f.Thm_ReciprocityTheory_ChartRestriction_DS_prSnd_apply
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
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.SmVec.word_cons
attribute [local simp] GlobalTheory.SmVec.word_nil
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
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.prFst_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.prSnd_apply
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
open Matrix Finset MeasureTheory Formalism.REAL Formalism.MainNotions.S Filter Topology GlobalTheory.CompanionTheory.PairingAnalysis
open scoped InnerProductSpace ENNReal
open CompanionTheory CompanionTheory.Lime CompanionTheory.Lime.T3
open ReciprocityTheory.ChartRestriction.DS (smD smE actM)
variable {n : ℕ} {ε : Fin (n + 1) → Bool} {ε' : Fin n → Bool} {e : Fin n ⊕ Unit ≃ Fin (n + 1)}
set_option maxHeartbeats 1600000
namespace CompanionTheory.Lime.T3
theorem _root_.solution : Lip := by
  intro n ε lam ε' B e A _ _ _ π ν hν hF hn hl hDS hB hg v hv hv1 g₀ Y δ hY hδ hδ1 X hX
  have hπ : IsURepOn (UJset ε) π := hDS.2.2.1
  have hn1 : 1 ≤ n := by omega
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  set b : ℕ := 2 * n ^ 2 + 1 with hb
  have hg' : Formalism.QuantumDeterminants.GapAtLeast ε lam (200 * ((n + 1 : ℕ) : ℝ) ^ 3) := by push_cast; exact hg
  have hY1 : 1 ≤ Y := (one_le_hsG (by omega) g₀).trans hY
  have hY0 : 0 ≤ hs (uMat g₀) := by rw [← nG_sq]; positivity
  have hNB : (n : ℝ) + 1 ≤ 4 * B := by have := le_four_mul (by omega) hl hB; push_cast at this; exact this
  have hB0 : 0 ≤ B := by linarith
  set T : ℝ := 8 * ((n : ℝ) + 1) * B * Y / δ with hT
  have T0 : 8 * ((n : ℝ) + 1) * B * Y ≤ T := by
    rw [hT, le_div_iff₀ hδ]
    exact mul_le_of_le_one_right (by have : 0 ≤ B := by linarith
                                     positivity) hδ1
  have T1 : 6 * (((n : ℝ) + 1) * Y) ≤ T := by
    have : 6 * (((n : ℝ) + 1) * Y) ≤ (8 * B) * (((n : ℝ) + 1) * Y) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have T2 : 18 ≤ T := by nlinarith
  have T3 : 16 * (n : ℝ) ^ 2 / δ ≤ T ^ 2 := by
    have : 16 * (n : ℝ) ^ 2 / δ ≤ 8 * T := by
      rw [hT, ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ hδ.le
      have : ((n : ℝ) + 1) * (n + 1) * 1 ≤ (n + 1) * (4 * B) * Y := by gcongr
      nlinarith
    nlinarith
  clear_value T
  have hsN : Real.sqrt ((n + 1 : ℕ) : ℝ) * Real.sqrt n ≤ n + 1 := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_le_iff]
    push_cast
    exact ⟨by linarith, by nlinarith⟩
  have hs1 : 1 ≤ Real.sqrt n := Real.one_le_sqrt.2 (by linarith)
  set P : ℝ := Real.exp 1 * Real.sqrt ((n + 1 : ℕ) : ℝ) * Y with hP
  set Q : ℝ := Real.sqrt n * Real.exp 2 with hQ
  have hP0 : 0 ≤ P := by positivity
  have hQ1 : 1 ≤ Q := one_le_mul_of_one_le_of_one_le hs1 (Real.one_le_exp (by norm_num))
  have T4 : P * Q ≤ T ^ 2 := by
    have e3 : Real.exp 1 * Real.exp 2 ≤ 27 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      have := Real.exp_one_lt_three
      have := Real.exp_pos 1
      nlinarith
    calc P * Q = (Real.exp 1 * Real.exp 2) * (Real.sqrt ((n + 1 : ℕ) : ℝ) * Real.sqrt n) * Y := by rw [hP, hQ]; ring
      _ ≤ 27 * (n + 1) * Y := by gcongr
      _ ≤ T ^ 2 := by nlinarith
  set D : ℝ := (P * Q) ^ (2 * b) with hD
  have hD0 : 0 ≤ D := by positivity
  have hDT : D ≤ T ^ (4 * b) := by
    rw [show 4 * b = 2 * (2 * b) by ring, pow_mul T]
    exact pow_le_pow_left₀ (by positivity) T4 _

  let f : UJ ε' → ℂ := fun k => ⟪π (uMat g₀) v, π (uMat (embG hF k)) (π (uMat g₀) v)⟫_ℂ
  have hf : ∀ k, ‖f k‖ ≤ P ^ (2 * b) * (nG k)⁻¹ ^ (2 * b) := by
    intro k
    have h1 := dec_conj (by omega) hπ (by positivity)
      (dec_low (by omega) le_rfl hl hDS hg' hv hv1 (A := 2 * b) (by omega) (by simp only [hb]; nlinarith)) g₀ (embG hF k)
    refine h1.trans (mul_le_mul ?_ (pow_le_pow_left₀ (by unfold nG; positivity)
      (inv_anti₀ (by linarith [one_le_nG hn1 k]) (nG_le_embG hF k)) _) (by unfold nG; positivity) (by positivity))
    rw [hP, mul_pow _ Y]
    gcongr
  have hτ : ∀ k : UJ ε', 0 < (nG k)⁻¹ ^ b ∧ (nG k)⁻¹ ^ b ≤ 1 := fun k =>
    ⟨by have := one_le_nG hn1 k; positivity,
      pow_le_one₀ (by unfold nG; positivity) (inv_le_one_of_one_le₀ (one_le_nG hn1 k))⟩
  set r := Real.sqrt (hs X) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hfin : ∀ C : ℝ, 0 ≤ C → C ≤ 3 * T ^ (4 * b) * r →
      ENNReal.ofReal (C * (2 * (16 * (n : ℝ) ^ 2 / δ) ^ (2 * n ^ 2))) ≤ ENNReal.ofReal (T ^ (20 * (n + 1) ^ 2) * r) := by
    intro C hC hC'
    refine ENNReal.ofReal_le_ofReal ?_
    calc _ ≤ (3 * T ^ (4 * b) * r) * (2 * (T ^ 2) ^ (2 * n ^ 2)) := by gcongr
      _ = 6 * T ^ (4 * b + 4 * n ^ 2) * r := by
          rw [← pow_mul, pow_add T, show 2 * (2 * n ^ 2) = 4 * n ^ 2 by ring]; ring
      _ ≤ T * T ^ (4 * b + 4 * n ^ 2) * r := by gcongr; linarith
      _ = T ^ (4 * b + 4 * n ^ 2 + 1) * r := by rw [← pow_succ']
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by simp only [hb]; nlinarith)) hr0
  have hs0 : 0 ≤ hs X := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  set X' : Matrix (Fin n) (Fin n) ℂ := ((r⁻¹ : ℝ) : ℂ) • X with hX'd
  have hX' : inG ε' X' := by
    have : Xᴴ * Jm ε' + Jm ε' * X = 0 := hX
    unfold inG
    rw [hX'd, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul,
      ← smul_add, this, smul_zero]
  have hX1 : hs X' ≤ 1 := by
    rw [hX'd, hs_smul, inv_pow, hr, Real.sq_sqrt hs0]
    exact inv_mul_le_one_of_le₀ le_rfl hs0
  have hXr : ((-r : ℝ) : ℂ) • X' = -X := by
    rcases hr0.eq_or_lt with h | h
    · have : X = 0 := eq_zero_of_hs (by rw [← Real.sq_sqrt hs0, ← hr, ← h]; ring)
      simp [hX'd, this]
    · rw [hX'd, smul_smul, ← Complex.ofReal_mul, neg_mul, mul_inv_cancel₀ h.ne']; simp
  obtain ⟨c, hc, hc0, hadd⟩ := exists_onePar hX'
  have hinv : ∀ s, (c s)⁻¹ = c (-s) := fun s => by
    rw [inv_eq_iff_mul_eq_one, ← hadd, add_neg_cancel, hc0]
  have hgoal : ∀ h : UJ ε', emb e (NormedSpace.exp (-X) * um h) = uMat (embG hF ((c r)⁻¹ * h)) := by
    intro h
    rw [hinv, ← hXr, ← hc]
    rfl
  simp only [hgoal]
  change ∫⁻ h, ‖f ((c r)⁻¹ * h) - f h‖ₑ ∂ν ≤ _ * ν (nearSet ε' δ)
  have hPD : P ^ (2 * b) ≤ D := pow_le_pow_left₀ hP0 (le_mul_of_one_le_right hP0 hQ1) _
  rcases le_total 1 r with hr1 | hr1
  · let F : UJ ε' → ℂ := fun k => ((D * (nG k)⁻¹ ^ b : ℝ) : ℂ)
    have hFn : ∀ k, ‖F k‖ = D * (nG k)⁻¹ ^ b := fun k => by
      rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hD0 (hτ k).1.le)]
    have hfF : ∀ k, ‖f k‖ₑ ≤ ‖F k‖ₑ := fun k => by
      rw [enorm_le_iff_norm_le, hFn]
      refine (hf k).trans (mul_le_mul hPD ?_ (by unfold nG; positivity) hD0)
      rw [two_mul, pow_add]
      exact mul_le_of_le_one_right (hτ k).1.le (hτ k).2
    have hFm : Measurable fun k => ‖F k‖ₑ := by
      have : Continuous (nG (ε := ε')) := (continuous_hs_real_place_taylor.comp (continuous_coeMatrix ε')).sqrt
      exact (Complex.measurable_ofReal.comp (measurable_const.mul (this.measurable.inv.pow_const b))).enorm
    have h1 := lint_le hn1 ν hD0 hδ hδ1 (f := F) fun k => (hFn k).le
    calc _ ≤ ∫⁻ h, ‖F ((c r)⁻¹ * h)‖ₑ + ‖F h‖ₑ ∂ν :=
          lintegral_mono fun h => enorm_sub_le.trans (add_le_add (hfF _) (hfF _))
      _ = 2 * ∫⁻ h, ‖F h‖ₑ ∂ν := by
          rw [lintegral_add_right _ hFm, lintegral_mul_left_eq_self (fun h => ‖F h‖ₑ), two_mul]
      _ ≤ 2 * (ENNReal.ofReal (D * (2 * (16 * (n : ℝ) ^ 2 / δ) ^ (2 * n ^ 2))) * ν (nearSet ε' δ)) :=
          mul_le_mul_right h1 _
      _ = ENNReal.ofReal ((2 * D) * (2 * (16 * (n : ℝ) ^ 2 / δ) ^ (2 * n ^ 2))) * ν (nearSet ε' δ) := by
          rw [← mul_assoc, mul_assoc 2 D, ENNReal.ofReal_mul zero_le_two]; simp
      _ ≤ _ := by
          refine mul_le_mul_left (hfin _ (by positivity) ?_) _
          have : 0 ≤ T ^ (4 * b) := by positivity
          nlinarith
  · obtain ⟨x, hx, -, hb2⟩ := low_bounds (by omega) hl hDS hB
      (fun a a' h => le_trans (by push_cast; have : (0 : ℝ) ≤ ((n : ℝ) + 1) ^ 3 := by positivity
                                  linarith) (hg a a' h)) hv hv1
    let d : ℝ → UJ ε := fun s => g₀⁻¹ * embG hF (c s) * g₀
    have d0 : d 0 = 1 := by simp [d, hc0]
    have dadd : ∀ s t, d (s + t) = d s * d t := fun s t => by simp only [d, hadd, map_mul]; group
    have dd : HasDerivAt (fun t => uMat (d t)) (uMat g₀⁻¹ * embL e X' * uMat g₀) 0 := by
      have e0 : (fun t => uMat (d t)) = fun t : ℝ => uMat g₀⁻¹ * emb e (NormedSpace.exp ((t : ℂ) • X')) * uMat g₀ := by
        funext t
        rw [← hc]
        rfl
      rw [e0]
      exact deriv_conj X' _ _
    set Z := uMat g₀⁻¹ * embL e X' * uMat g₀ with hZ
    have hZ1 : Real.sqrt (hs Z) ≤ Y := by
      have a1 : Real.sqrt (hs (embL e X')) ≤ 1 := by
        refine Real.sqrt_le_one.2 ?_
        change hs (Matrix.reindex e e (Matrix.fromBlocks X' 0 0 0)) ≤ 1
        rw [hs_block]; simpa using hX1
      have a2 : Real.sqrt (hs (uMat g₀⁻¹)) = nG g₀ := nG_inv g₀
      have a3 : 0 ≤ nG g₀ := Real.sqrt_nonneg _
      calc _ ≤ Real.sqrt (hs (uMat g₀⁻¹ * embL e X')) * nG g₀ := sqrt_frobenius_mul_le _ _
        _ ≤ (nG g₀ * 1) * nG g₀ := by
            refine mul_le_mul_of_nonneg_right ((sqrt_frobenius_mul_le _ _).trans ?_) a3
            rw [a2]; gcongr
        _ = hs (uMat g₀) := by rw [← nG_sq]; ring
        _ ≤ Y := hY
    clear_value Z
    have hM : ‖actM (smE ε π) Z (actM (smE ε π) Z x)‖ ≤ T ^ (4 * b) := by
      refine (hb2 Z).trans ?_
      have hZ0 : 0 ≤ hs Z := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
      have a1 : Real.sqrt ((n + 1 : ℕ) : ℝ) ≤ n + 1 :=
        (le_mul_of_one_le_right (Real.sqrt_nonneg _) hs1).trans hsN
      have a2 : Real.sqrt (hs Z) * (8 * Real.sqrt ((n + 1 : ℕ) : ℝ) * (B + 2)) ≤ T ^ 2 := by
        calc _ ≤ Y * (8 * (n + 1) * (4 * B)) := by gcongr <;> linarith
          _ = 4 * (8 * ((n : ℝ) + 1) * B * Y) := by ring
          _ ≤ 4 * T := by linarith
          _ ≤ T ^ 2 := by nlinarith
      calc _ = (Real.sqrt (hs Z) * (8 * Real.sqrt ((n + 1 : ℕ) : ℝ) * (B + 2))) ^ 2 := by
            rw [mul_pow (Real.sqrt (hs Z)), Real.sq_sqrt hZ0]
        _ ≤ (T ^ 2) ^ 2 := pow_le_pow_left₀ (by have : 0 ≤ B := by linarith
                                                positivity) a2 2
        _ = T ^ 4 := by ring
        _ ≤ _ := pow_le_pow_right₀ (by linarith) (by omega)
    refine (lint_le hn1 ν (C := 3 * T ^ (4 * b) * r) (by positivity) hδ hδ1 fun h => ?_).trans
      (mul_le_mul_left (hfin _ (by positivity) le_rfl) _)
    set u : A := π (uMat (g₀⁻¹ * embG hF h * g₀)) v with hu
    have hid : ∀ s, ⟪π (uMat (d s)) (x : A), u⟫_ℂ = f ((c s)⁻¹ * h) := by
      intro s
      have a1 := hπ.1.2 _ (embG hF ((c s)⁻¹ * h)).2 _ g₀.2
      have a2 : π (uMat (embG hF ((c s)⁻¹ * h))) (π (uMat g₀) v) = π (uMat (embG hF ((c s)⁻¹ * h) * g₀)) v := by
        change _ = π (uMat (embG hF ((c s)⁻¹ * h)) * uMat g₀) v
        rw [a1]; rfl
      simp only [f]
      rw [hx, hu, a2, inner_move hπ, inner_move hπ]
      congr 3
      simp only [d, map_mul, map_inv]
      group
    have hη : ∀ s ∈ Set.Icc (0 : ℝ) 2, ‖⟪π (uMat (d s)) (x : A), u⟫_ℂ‖ ≤ D * ((nG h)⁻¹ ^ b) ^ 2 := by
      intro s hs'
      rw [hid]
      refine (hf _).trans ?_
      have a1 : nG (c s) ≤ Q := by
        unfold nG
        rw [hc, Real.sqrt_le_iff]
        refine ⟨by positivity, (ReciprocityTheory.ChartRestriction.DS.S7.hs_exp_leVG _).trans ?_⟩
        have a2 : Real.sqrt (ReciprocityTheory.ChartRestriction.DS.S7.hs ((s : ℂ) • X')) ≤ 2 := by
          change Real.sqrt (hs _) ≤ 2
          rw [hs_smul, Real.sqrt_le_iff]
          refine ⟨by norm_num, ?_⟩
          have : 0 ≤ hs X' := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
          have : s ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ hs'.1 hs'.2 2
          nlinarith
        rw [hQ, mul_pow, Real.sq_sqrt (by linarith), ← Real.exp_nat_mul]
        gcongr
        push_cast
        linarith
      have a3 : nG h ≤ Q * nG ((c s)⁻¹ * h) := by
        have := nG_mul (c s) ((c s)⁻¹ * h)
        rw [mul_inv_cancel_left] at this
        exact this.trans (mul_le_mul_of_nonneg_right a1 (Real.sqrt_nonneg _))
      have a4 := one_le_nG hn1 h
      have a5 := one_le_nG hn1 ((c s)⁻¹ * h)
      have a6 : (nG ((c s)⁻¹ * h))⁻¹ ≤ Q * (nG h)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ (by linarith), inv_mul_le_iff₀ (by linarith)]; linarith
      calc _ ≤ P ^ (2 * b) * (Q * (nG h)⁻¹) ^ (2 * b) := by gcongr
        _ = _ := by rw [hD]; ring
    have h1 := coef_interp hπ x d0 dadd dd (by rw [hu, hπ.2.1 _ (g₀⁻¹ * embG hF h * g₀).2, hv1]) hM hη (hτ h).1 (hτ h).2
      ⟨hr0, hr1⟩
    rw [hid, hid, hc0, inv_one, one_mul] at h1
    refine h1.trans ?_
    have a1 := (hτ h).1
    have e1 : 2 * (D * ((nG h)⁻¹ ^ b) ^ 2) / (nG h)⁻¹ ^ b = 2 * D * (nG h)⁻¹ ^ b := by field_simp
    rw [e1]
    have : 0 ≤ (nG h)⁻¹ ^ b * r := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hDT this]
end CompanionTheory.Lime.T3
