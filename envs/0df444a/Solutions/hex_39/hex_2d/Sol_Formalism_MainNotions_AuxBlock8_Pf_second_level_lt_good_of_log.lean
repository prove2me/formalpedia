-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.second_level_lt_good_of_log
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:25:57.893409+00:00
-- url     : https://prove2.me/submissions/4bbea1a1-ac41-455a-85bc-bb7044f253b6

import Definitions.hex_65.hex_9b.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_SlopeEstimateOfLemmaBSlopeLine
import Definitions.hex_fe.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_MeanNum
import Theorems.hex_ad.hex_e1.Thm_Formalism_MainNotions_AuxBlock8_Pf_inv_delta1
import Theorems.hex_08.hex_ea.Thm_Formalism_MainNotions_AuxBlock8_Pf_k_le_x_pow_six
import Theorems.hex_de.hex_85.Thm_Formalism_MainNotions_AuxBlock8_Pf_one_le_k
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_64.hex_38.Thm_Formalism_MainNotions_AuxBlock8_Pf_sc_x_pos
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow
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
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G Filter
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf
namespace Formalism.MainNotions.AuxBlock8.Pf
theorem _root_.solution {D : D7} (L : SizeData₂ D) (hS : Formalism.MainNotions.SizesAt L) (hx : Real.exp 1 ≤ L.sc.x)
    (h : 514 * Real.log L.sc.x ≤ L.sc.x ^ (L.sc.eps / 8)) : L2 D L.sc < goodU L.sc.delta1 := by
  have hx0 := sc_x_pos L.sc
  have lx1 : 1 ≤ Real.log L.sc.x := (Real.le_log_iff_exp_le hx0).2 hx
  have hk1 := one_le_k D
  have hk6 := k_le_x_pow_six L hS
  have hlk : Real.log (D.R.k : ℝ) ≤ 6 * Real.log L.sc.x := by
    have := Real.log_le_log (by linarith) hk6
    rwa [Real.log_rpow hx0] at this
  have hlk0 : 0 ≤ Real.log (D.R.k : ℝ) := Real.log_nonneg hk1
  have hxA : 0 < L.sc.x ^ Scale.A := Real.rpow_pos_of_pos hx0 _
  have hZ : Real.log (((D.R.k : ℝ) * L.sc.x ^ Scale.A) ^ 4) = 4 * (Real.log (D.R.k : ℝ) + 26 * Real.log L.sc.x) := by
    rw [Real.log_pow, Real.log_mul (by linarith) hxA.ne', Real.log_rpow hx0]
    unfold Scale.A
    push_cast
    ring
  have hL1 : ∀ p : ℕ, p.Prime → L1 D L.sc p ≤ ⌈256 * Real.log L.sc.x⌉₊ := by
    intro p hp
    unfold L1
    apply Nat.ceil_mono
    unfold Real.logb
    rw [hZ]
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have hlp : (1 / 2 : ℝ) ≤ Real.log p := le_trans hl2 (Real.log_le_log (by norm_num) hp2)
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hsup : sSup {l | ∃ p : ℕ, p.Prime ∧ D.host.cls p = PrimeClass.inertClass ∧ l = L1 D L.sc p} ≤
      ⌈256 * Real.log L.sc.x⌉₊ := by
    rcases Set.eq_empty_or_nonempty {l | ∃ p : ℕ, p.Prime ∧ D.host.cls p = PrimeClass.inertClass ∧ l = L1 D L.sc p} with h0 | h0
    · rw [h0]; simp
    · apply csSup_le h0
      rintro l ⟨p, hp, _, rfl⟩
      exact hL1 p hp
  have hc := Nat.ceil_lt_add_one (by positivity : 0 ≤ 256 * Real.log L.sc.x)
  have hU : L.sc.x ^ (L.sc.eps / 8) ≤ (goodU L.sc.delta1 : ℝ) := by
    unfold goodU
    rw [inv_delta1]
    exact Nat.le_ceil _
  have h2 : ((L2 D L.sc : ℕ) : ℝ) ≤ 2 * (⌈256 * Real.log L.sc.x⌉₊ : ℝ) := by
    unfold L2
    push_cast
    have : ((sSup {l | ∃ p : ℕ, p.Prime ∧ D.host.cls p = PrimeClass.inertClass ∧ l = L1 D L.sc p} : ℕ) : ℝ) ≤
        (⌈256 * Real.log L.sc.x⌉₊ : ℝ) := by exact_mod_cast hsup
    linarith
  have : ((L2 D L.sc : ℕ) : ℝ) < (goodU L.sc.delta1 : ℝ) := by linarith
  exact_mod_cast this
end Formalism.MainNotions.AuxBlock8.Pf
