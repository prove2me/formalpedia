-- Prove2me | solution 1 for Formalism.L2.Forms.interlaceQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T05:22:22.216172+00:00
-- url     : https://prove2.me/submissions/6a4cfa62-6564-41a7-bd4c-ee1c172750b5

import Definitions.hex_51.hex_4d.Def_Formalism_LocalToGlobal_HermitianForms_FormsTied
import Definitions.hex_70.hex_30.Def_Formalism_LocalToGlobal_HermitianForms_Interlace
import Theorems.hex_6b.hex_8c.Thm_Formalism_L2_Forms_uN_eq
import Theorems.hex_03.hex_5c.Thm_Formalism_L2_Forms_vN_eq
import Theorems.hex_2c.hex_f5.Thm_Formalism_L2_Forms_bN_eq
import Theorems.hex_15.hex_a3.Thm_Formalism_L2_Forms_eN_eq
import Theorems.hex_8b.hex_ca.Thm_Formalism_L2_Forms_half_gap
import Theorems.hex_e5.hex_65.Thm_P2M_Formalism_L2_Forms_half_gap__f32c3b9c300b
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open Formalism Formalism.L2 Formalism.L2.Forms
open Formalism.BasicNotions
namespace Formalism.L2.Forms
theorem _root_.solution (R : Ranks) (h : HCParam R) (n : ℕ) (hn : n < R.N R.m - 1) :
    sgQ R h n ≤ lamQ R h n ∧ lamQ R h (n + 1) ≤ sgQ R h n := by
  have hk := R.m_add_three_le_k
  have hm := R.two_le_m
  unfold Ranks.N at hn
  by_cases h1 : n < R.k - 1
  · have hnk : n < R.k := by omega
    have hnk1 : n + 1 < R.k := by omega
    have g1 := half_gap _ _ (h.u_half ⟨n, hnk⟩) (h.v_int ⟨n, h1⟩) (h.u_gt_v ⟨n, h1⟩)
    have g2 := half_gap' _ _ (h.u_half ⟨n + 1, hnk1⟩) (h.v_int ⟨n, h1⟩) (h.v_gt_u ⟨n, h1⟩)
    rw [uN_eq, vN_eq] at g1 g2
    simp only [sgQ, lamQ, if_pos h1, if_pos hnk, if_pos hnk1]
    push_cast
    constructor <;> linarith
  · obtain ⟨a, ha⟩ : ∃ a, n = R.k - 1 + a := ⟨n - (R.k - 1), by omega⟩
    have ha' : n - (R.k - 1) = a := by omega
    have hq : a / (R.t + 1) < R.m := by
      apply Nat.div_lt_of_lt_mul
      rw [Nat.mul_comm]; omega
    have hdm := Nat.div_add_mod a (R.t + 1)
    have hr := Nat.mod_lt a (Nat.succ_pos R.t)
    set q := a / (R.t + 1) with hqd
    set ρ := a % (R.t + 1) with hρd
    have hnQ : (n : ℚ) = (R.k : ℚ) - 1 + ((R.t : ℚ) + 1) * q + ρ := by
      have : n + 1 = R.k + ((R.t + 1) * q + ρ) := by omega
      have h2 : ((n + 1 : ℕ) : ℚ) = ((R.k + ((R.t + 1) * q + ρ) : ℕ) : ℚ) := by rw [this]
      push_cast at h2; linarith
    have hn1 : ¬ (n + 1 < R.k) := by omega
    have hi1 : (n + 1 - R.k) / (R.t + 1) = q := by
      have : n + 1 - R.k = a := by omega
      rw [this]
    have gbe := h.gap_be ⟨q, hq⟩
    rw [eN_eq, bN_eq] at gbe
    simp only [sgQ, lamQ, if_neg h1, if_neg hn1, ha', hi1, wG, ← hqd, ← hρd]
    by_cases hρ : ρ = 0
    · simp only [if_pos hρ]
      rw [hρ] at hnQ
      by_cases hq0 : q = 0
      · have hnk : n < R.k := by
          have : a = 0 := by rw [← hdm, hρ, hq0]; simp
          omega
        have hnk' : n = R.k - 1 := by omega
        have g0 := h.u_last_gt (by omega) (by omega)
        have g1 := half_gap _ _ (h.u_half ⟨R.k - 1, by omega⟩) (by
          obtain ⟨z, hz⟩ := h.b_int ⟨0, by omega⟩
          exact ⟨-z, by rw [hz]; push_cast; ring⟩) g0
        rw [uN_eq, bN_eq] at g1
        simp only [if_pos hnk]
        rw [hq0] at hnQ gbe ⊢
        rw [hnk']
        rw [hnk'] at hnQ
        push_cast at hnQ ⊢
        constructor <;> linarith
      · have hnk : ¬ n < R.k := by
          have : 0 < q := Nat.pos_of_ne_zero hq0
          have : R.t + 1 ≤ (R.t + 1) * q := Nat.le_mul_of_pos_right _ this
          omega
        obtain ⟨q', hq'⟩ : ∃ q', q = q' + 1 := Nat.exists_eq_succ_of_ne_zero hq0
        have hi0 : (n - R.k) / (R.t + 1) = q' := by
          have : n - R.k = (R.t + 1) * q' + R.t := by
            have h3 : a = (R.t + 1) * (q' + 1) := by rw [← hdm, hρ, hq']; simp
            rw [Nat.mul_add] at h3
            omega
          rw [this, Nat.mul_add_div (Nat.succ_pos _)]
          rw [Nat.div_eq_of_lt (Nat.lt_succ_self _)]; simp
        have geb := h.gap_eb ⟨q', by omega⟩ (by show q' + 1 < R.m; omega)
        rw [eN_eq] at geb
        have geb' : ((R.t : ℚ) + 3) / 2 ≤ bN h (q' + 1) - eN h q' := by
          rw [← bN_eq h (q' + 1) (by omega)]; exact geb
        simp only [if_neg hnk, hi0]
        rw [hq'] at hnQ gbe ⊢
        push_cast at hnQ ⊢
        constructor <;> nlinarith
    · simp only [if_neg hρ]
      have hnk : ¬ n < R.k := by omega
      have hi0 : (n - R.k) / (R.t + 1) = q := by
        obtain ⟨ρ', hρ'⟩ : ∃ ρ', ρ = ρ' + 1 := Nat.exists_eq_succ_of_ne_zero hρ
        have : n - R.k = (R.t + 1) * q + ρ' := by omega
        rw [this, Nat.mul_add_div (Nat.succ_pos _)]
        rw [Nat.div_eq_of_lt (by omega)]; simp
      simp only [if_neg hnk, hi0]
      push_cast
      constructor <;> nlinarith
end Formalism.L2.Forms
