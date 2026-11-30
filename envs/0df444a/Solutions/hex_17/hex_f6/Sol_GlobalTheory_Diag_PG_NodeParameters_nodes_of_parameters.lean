-- Prove2me | solution 1 for GlobalTheory.Diag.PG.NodeParameters.nodes_of_parameters
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:01:22.759768+00:00
-- url     : https://prove2.me/submissions/6242c1c8-8ff7-40ce-9c31-e05e9d805273

import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Definitions.hex_b8.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ToGlob0
import Definitions.hex_91.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NodesOfSizeData
import Theorems.hex_9c.hex_f9.Thm_GlobalTheory_Diag_PG_NodeParameters_exp_big
import Theorems.hex_99.hex_15.Thm_P2M_GlobalTheory_Diag_PG_NodeParameters_w___eq_567bb07e0ccb
import Theorems.hex_f5.hex_14.Thm_GlobalTheory_Diag_PG_NodeParameters_top_real
import Theorems.hex_71.hex_c5.Thm_GlobalTheory_Diag_PG_NodeParameters_node_real
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a9.hex_8b.Thm_Formalism_MainNotions_S_wj_ge
import Theorems.hex_37.hex_0c.Thm_P2M_Formalism_MainNotions_S_w___le_b_d69d1e90de81
import Theorems.hex_64.hex_0c.Thm_P2M_Formalism_MainNotions_S_w___pos_6246db8a0cab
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.Diag.PG
noncomputable section
open GlobalTheory GlobalTheory.Diag GlobalTheory.Diag.PG GlobalTheory.Diag.PG.NodeParameters
namespace GlobalTheory.Diag.PG.NodeParameters
theorem _root_.solution : ∀ eps : ℝ, 0 < eps → eps < 1 / 52 → ∃ x0 : ℝ, ∀ (D : D7) (L : SizeData₂ D)
    (_ : ParameterChoice' D L), SizesAt L → L.sc.eps = eps → x0 ≤ L.sc.x → Nodes D L.sc.x eps := by
  intro eps he he52
  refine ⟨max 2 ((4 + 18 / eps) ^ (3 / eps)), ?_⟩
  intro D L P hS heps hx
  subst heps
  have hx2 : 2 ≤ L.sc.x := le_trans (le_max_left _ _) hx
  have hxb : (4 + 18 / L.sc.eps) ^ (3 / L.sc.eps) ≤ L.sc.x := le_trans (le_max_right _ _) hx
  obtain ⟨hN, -, hK, -, hT, -, -, -, -, -, -, -, -, hEta, -, -, -, -, hBm, -⟩ := hS
  obtain ⟨hA, hB⟩ := exp_big he (by linarith) hxb
  have hx1 : (1 : ℝ) ≤ L.sc.x := by linarith
  have hx0 : (0 : ℝ) < L.sc.x := by linarith
  have hbdef : bx L.sc.x L.sc.eps = L.sc.b := rfl
  have hbe : Real.exp (L.sc.x ^ L.sc.eps) = L.sc.b := rfl
  have hXe : Real.exp (L.sc.x ^ (L.sc.eps / 3)) = L.sc.X' := rfl
  rw [hbe] at hA hB
  rw [hXe] at hA
  have hb1 : 1 ≤ L.sc.b := Real.one_le_exp (Real.rpow_nonneg hx0.le _)
  have hb0 : 0 < L.sc.b := by linarith
  have hX0 : 0 < L.sc.X' := by unfold Scale.X'; positivity
  have hn0 : (0 : ℝ) < D.R.n := by
    have : 0 < D.R.n := D.R.ord_pos
    exact_mod_cast this

  have hth : szTh L = L.sc.eps / 100 := rfl
  have hn3 : (D.R.n : ℝ) ≤ L.sc.x ^ 3 := by
    have h := hN.2
    rw [hth] at h
    have e := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith : 2 + 8 * L.sc.eps + L.sc.eps / 100 ≤ (3 : ℝ))
    have e3 : L.sc.x ^ (3 : ℝ) = L.sc.x ^ (3 : ℕ) := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [e3] at e
    exact le_trans h e
  have hk5 : (D.R.k : ℝ) ≤ L.sc.x ^ 5 := by
    have h := hK.2
    rw [hth] at h
    have e := Real.rpow_le_rpow_of_exponent_le hx1
      (by linarith : 9 / 2 + 10 * L.sc.eps + L.sc.eps / 100 ≤ (5 : ℝ))
    have e5 : L.sc.x ^ (5 : ℝ) = L.sc.x ^ (5 : ℕ) := by
      rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [e5] at e
    exact le_trans h e

  have hw0 := S.w''_pos L
  have hsq : Real.sqrt L.sc.b ≤ L.sc.w'' D.R.n / 2 := by
    have hw := w''_eq L
    have hn6 : (D.R.n : ℝ) ^ 2 ≤ L.sc.x ^ 6 := by
      have := pow_le_pow_left₀ hn0.le hn3 2
      rw [← pow_mul] at this; simpa using this
    have h4 : 4 * L.sc.X' ^ 2 * (D.R.n : ℝ) ^ 2 ≤ L.sc.b := by
      have : 4 * L.sc.X' ^ 2 * (D.R.n : ℝ) ^ 2 ≤ 4 * L.sc.X' ^ 2 * L.sc.x ^ 6 :=
        mul_le_mul_of_nonneg_left hn6 (by positivity)
      linarith
    have hw0' : 0 ≤ L.sc.w'' D.R.n / 2 := by positivity
    rw [← Real.sqrt_sq hw0']
    apply Real.sqrt_le_sqrt
    rw [hw, div_div, div_pow, le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left h4 hb0.le
    nlinarith
  have hwb := S.w''_le_b L
  have hk3 : 3 ≤ D.R.k := by have := D.R.m_add_three_le_k; omega
  have hk3r : (3 : ℝ) ≤ D.R.k := by exact_mod_cast hk3
  have hm0 : 0 < D.R.m := by have := D.R.two_le_m; omega
  refine ⟨?_, ?_, ?_⟩
  ·
    intro τ j
    refine ⟨?_, L.b_le τ j⟩
    have hwj := S.wj_ge L τ (j.1 + 1) (by omega) (by omega)
    have e : wj D (j.1 + 1) τ = (((D.hc τ).e j : ℚ) : ℝ) := by
      have : j.1 + 1 - 1 < D.R.m := by omega
      simp only [wj, dif_pos this]
      rfl
    rw [e] at hwj
    have hc := abs_le.1 (L.be_close τ j j)
    push_cast at hc
    rw [hbdef]
    exact node_real hwj hc.1 hT.1 L.etaSz_pos hEta.2.2.2.1 hx2 hw0 hsq
  ·
    intro τ
    exact hBm τ hm0
  ·
    rintro τ ⟨t, ht⟩
    have hk0 : 0 < D.R.k := by omega
    obtain ⟨hu1, huk⟩ := L.top_u τ t hk0 ht
    have hden : 1 ≤ (D.R.k : ℝ) * L.sc.x ^ (Scale.A / 2) := by
      have h1 : 1 ≤ L.sc.x ^ (Scale.A / 2) := Real.one_le_rpow hx1 (by unfold Scale.A; norm_num)
      have h2 : (1 : ℝ) ≤ D.R.k := by linarith
      calc (1 : ℝ) = 1 * 1 := by norm_num
        _ ≤ _ := mul_le_mul h2 h1 zero_le_one (by linarith)
    have hb'0 : 0 ≤ L.sc.b' := by unfold Scale.b' Scale.a Scale.b Scale.X'; positivity
    rw [hbdef]
    exact top_real hx1 hb1 rfl hden hk3r hk5 hB (le_trans hsq (by linarith)) hu1 huk (L.aT_win t) (L.bT_ge t) hb'0
      (L.top_b τ t hm0 ht) (P.topPlace_first_bound τ t hm0 ht)
end GlobalTheory.Diag.PG.NodeParameters
