-- Prove2me | solution 1 for CompanionTheory.Lime.T3.h_integrability
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T14:20:59.836976+00:00
-- url     : https://prove2.me/submissions/2779fe59-f016-47da-b91e-c3db9862dbeb

import Definitions.hex_bb.hex_e6.Def_Development_WeilBound_CoreStatements_OrbitDecayEstimates_CurveDerivativeDecay_OrbitDeriv
import Definitions.hex_79.hex_bb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_HeBranching
import Definitions.hex_f5.hex_bb.Def_Development_WeilBound_CoreStatements_OrbitDecayEstimates_CurveDerivativeDecay_HIntegrability
import Theorems.hex_23.hex_17.Thm_CompanionTheory_Lime_T3_col_emb
import Theorems.hex_f0.hex_2c.Thm_CompanionTheory_Lime_T3_nG_le_embG
import Theorems.hex_a0.hex_c5.Thm_CompanionTheory_Lime_T3_colSq_le_hs
import Theorems.hex_74.hex_0e.Thm_CompanionTheory_Lime_T3_colSq_pos
import Theorems.hex_b2.hex_8d.Thm_CompanionTheory_Lime_T3_rpow_hs
import Theorems.hex_61.hex_92.Thm_CompanionTheory_Lime_T3_lint_le
import Theorems.hex_88.hex_f3.Thm_CompanionTheory_Lime_T3_nG_inv
import Theorems.hex_e6.hex_20.Thm_CompanionTheory_Lime_T3_nG_mul
import Theorems.hex_04.hex_2c.Thm_CompanionTheory_Lime_T3_one_le_nG
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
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
variable {n : ℕ} {ε : Fin (n + 1) → Bool} {ε' : Fin n → Bool} {e : Fin n ⊕ Unit ≃ Fin (n + 1)}
namespace CompanionTheory.Lime.T3
theorem _root_.solution : HInt := by
  intro n ε ε' e ν hν hF hn φ C δ hC hδ hδ1 hd g
  set b : ℕ := 2 * n ^ 2 + 1 with hb
  set a : ℕ := 2 * (n + 1) + 5 with ha
  have hn1 : 1 ≤ n + 1 := by omega
  have hbd : BddBelow (Set.range fun h => nG (g * embG hF h)) := ⟨1, by rintro _ ⟨h, rfl⟩; exact one_le_nG hn1 _⟩
  have hi1 : 1 ≤ ⨅ h, nG (g * embG hF h) := le_ciInf fun h => one_le_nG hn1 _
  obtain ⟨h1, hh1⟩ := exists_lt_of_ciInf_lt (show (⨅ h, nG (g * embG hF h)) < 2 * ⨅ h, nG (g * embG hF h) by linarith)
  set g1 := g * embG hF h1 with hg1
  set y := colSq (uMat g) (zi e) with hy
  have hy0 : 0 < y := colSq_pos g _
  have hG1 := one_le_nG hn1 g1
  have hyG : Real.sqrt y ≤ nG g1 := by
    refine Real.sqrt_le_sqrt ?_
    rw [hy, ← col_emb (e := e) (uMat g) (uMat h1)]
    exact colSq_le_hs _ _
  have hsy : 0 < Real.sqrt y := Real.sqrt_pos.2 hy0
  have hpt : ∀ h : UJ ε', ‖φ (um g * emb e (um (h1 * h)))‖ ≤
      (C * 2 ^ (a + b) * (Real.sqrt y)⁻¹ ^ a) * (nG h)⁻¹ ^ b := by
    intro h
    have e1 : um g * emb e (um (h1 * h)) = uMat (g1 * embG hF h) := by
      rw [hg1, mul_assoc, ← map_mul]; rfl
    set t := nG (g1 * embG hF h) with ht
    have ht1 : 1 ≤ t := one_le_nG hn1 _
    have hh := one_le_nG (by omega : 1 ≤ n) h
    have t1 : nG g1 ≤ 2 * t := by
      have := ciInf_le hbd (h1 * h)
      rw [map_mul, ← mul_assoc] at this
      linarith
    have t2 : nG h ≤ nG g1 * t := by
      refine (nG_le_embG hF h).trans ?_
      have := nG_mul g1⁻¹ (g1 * embG hF h)
      rwa [inv_mul_cancel_left, nG_inv] at this
    have s1 : t⁻¹ ≤ 2 * (nG g1)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by linarith), inv_mul_le_iff₀ (by linarith)]; linarith
    have s2 : t⁻¹ ≤ nG g1 * (nG h)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by linarith), inv_mul_le_iff₀ (by linarith)]; linarith
    have s3 := rpow_hs hn1 (g1 * embG hF h) (a + b + b) (a := 3 * ((n : ℝ) + 1) ^ 2) (by
      simp only [ha, hb]; push_cast; have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith)
    have s4 : t⁻¹ ^ (a + b + b) ≤ (2 * (nG g1)⁻¹) ^ (a + b) * (nG g1 * (nG h)⁻¹) ^ b := by
      rw [pow_add _ (a + b)]
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) s1 _) (pow_le_pow_left₀ (by positivity) s2 _) (by positivity)
        (by positivity)
    have s5 : (2 * (nG g1)⁻¹) ^ (a + b) * (nG g1 * (nG h)⁻¹) ^ b = 2 ^ (a + b) * (nG g1)⁻¹ ^ a * (nG h)⁻¹ ^ b := by
      have : (nG g1)⁻¹ ^ b * nG g1 ^ b = 1 := by rw [← mul_pow, inv_mul_cancel₀ (by linarith), one_pow]
      rw [mul_pow, mul_pow, pow_add (nG g1)⁻¹]
      linear_combination (2 ^ (a + b) * (nG g1)⁻¹ ^ a * (nG h)⁻¹ ^ b) * this
    have s6 : (nG g1)⁻¹ ^ a ≤ (Real.sqrt y)⁻¹ ^ a := pow_le_pow_left₀ (by positivity) (inv_anti₀ hsy hyG) a
    rw [e1]
    refine (hd _).trans ?_
    calc C * hs (uMat (g1 * embG hF h)) ^ (-(3 * ((n : ℝ) + 1) ^ 2))
        ≤ C * (2 ^ (a + b) * (Real.sqrt y)⁻¹ ^ a * (nG h)⁻¹ ^ b) := by
          refine mul_le_mul_of_nonneg_left (s3.trans (s4.trans (s5.le.trans ?_))) hC
          gcongr
      _ = _ := by ring
  rw [← lintegral_mul_left_eq_self (fun h : UJ ε' => ‖φ (um g * emb e (um h))‖ₑ) h1]
  refine (lint_le (by omega) ν (by positivity) hδ hδ1 hpt).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
  have e2 : (Real.sqrt y)⁻¹ ^ a = y ^ (-((2 * ((n : ℝ) + 1) + 5) / 2)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hy0.le, ← Real.rpow_natCast, ← Real.rpow_mul hy0.le]
    congr 1
    simp only [ha]; push_cast; ring
  set T : ℝ := 100 * ((n : ℝ) + 1) ^ 2 / δ with hT
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have T1 : 16 * (n : ℝ) ^ 2 / δ ≤ T := div_le_div_of_nonneg_right (by nlinarith) hδ.le
  have T2 : 2 ≤ T := by rw [hT, le_div_iff₀ hδ]; nlinarith
  have T3 : (2 : ℝ) ^ (a + b) * (2 * (16 * (n : ℝ) ^ 2 / δ) ^ (2 * n ^ 2)) ≤ T ^ (10 * (n + 1) ^ 2) := by
    calc _ ≤ T ^ (a + b) * (T * T ^ (2 * n ^ 2)) := by gcongr
      _ = T ^ (a + b + 1 + 2 * n ^ 2) := by ring
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by simp only [ha, hb]; nlinarith)
  rw [e2]
  calc _ = C * (2 ^ (a + b) * (2 * (16 * (n : ℝ) ^ 2 / δ) ^ (2 * n ^ 2))) * y ^ (-((2 * ((n : ℝ) + 1) + 5) / 2)) := by ring
    _ ≤ _ := by gcongr
end CompanionTheory.Lime.T3
