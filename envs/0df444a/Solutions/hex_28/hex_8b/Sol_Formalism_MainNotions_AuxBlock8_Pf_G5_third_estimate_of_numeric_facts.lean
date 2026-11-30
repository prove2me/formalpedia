-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.G5.third_estimate_of_numeric_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:30:09.936748+00:00
-- url     : https://prove2.me/submissions/266e9297-f6d3-4108-b6a9-5c98b9bfe7ea

import Definitions.hex_2b.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_SecondConstantNonneg
import Definitions.hex_47.hex_df.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_NumData
import Definitions.hex_13.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_ThirdEstimateOfNumericFacts
import Theorems.hex_3c.hex_e4.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_inWin_of_boxT
import Theorems.hex_be.hex_68.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_sum_le_count
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_55.hex_2a.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_Sc_facts
import Theorems.hex_72.hex_25.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_ask_bounds
import Theorems.hex_30.hex_c1.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_ask_high
import Theorems.hex_28.hex_d6.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_cfl_nonneg
import Theorems.hex_92.hex_51.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_first_constant_nonneg
import Theorems.hex_2a.hex_91.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_fl_bounds
import Theorems.hex_ac.hex_ce.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_lifts_card
import Theorems.hex_70.hex_b0.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_n_pos
import Theorems.hex_24.hex_ea.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_sum_ite_mem_le
import Theorems.hex_42.hex_e2.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_thS_bounds
import Theorems.hex_5a.hex_8d.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_thW_bounds
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_0e.hex_c0.Thm_P2M_Formalism_MainNotions_AuxBlock8_Pf_G5_one_le_X__260d2170514e
import Theorems.hex_52.hex_93.Thm_P2M_Formalism_MainNotions_AuxBlock8_Pf_G5_sc_w___pos_019f657605b7
import Theorems.hex_63.hex_75.Thm_P2M_Formalism_MainNotions_AuxBlock8_Pf_X__le_X___f0579b2763dc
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
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf Formalism.MainNotions.AuxBlock8.Pf.G5
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.AuxBlock8.Pf.G5
theorem _root_.solution (P : ParameterChoice' D L) (X : Inst D L) (K : Consts) (C : ℝ) (hC : 0 ≤ C) (N : NumT D L C) :
    WeightedPrimeSumBound D L X K C := by
  classical
  have hX1 : 1 ≤ L.sc.X'' D.R.n := by
    have := X'_le_X'' L.sc D.R.n (n_pos D); have := one_le_X' L.sc; linarith
  refine ⟨fun a ha b hb S hS => ?_, fun S hS => ⟨?_, ?_⟩⟩
  · have h := inWin_of_boxT ha hb
    obtain ⟨hS1, hS2⟩ := Sc_facts P
    obtain ⟨hth0, hth1⟩ := thS_bounds P
    have hm : (0 : ℝ) ≤ (D.R.m : ℝ) := Nat.cast_nonneg _
    have hN : (0 : ℝ) ≤ (D.host.TT.card : ℝ) := Nat.cast_nonneg _
    have hM : (0 : ℝ) ≤ (D.R.m : ℝ) * (D.host.TT.card : ℝ) := mul_nonneg hm hN
    obtain ⟨ht0, ht1⟩ := thW_bounds D L.sc
    have hw := sc_w''_pos L.sc D.R.n (n_pos D)
    have hl2 : 0 ≤ Real.log (2 * L.sc.X'' D.R.n) := Real.log_nonneg (by linarith)
    have hcoef : 0 ≤ Real.log (2 * L.sc.X'' D.R.n) *
        ((D.R.m : ℝ) * (D.host.TT.card : ℝ) * (thW D L.sc * L.sc.w'' D.R.n + L.Sc)) := by positivity
    set R9 : Finset ℕ := Finset.Ioc ⌊L.sc.X'' D.R.n⌋₊ ⌈L.sc.X'' D.R.n * (1 + thS L)⌉₊ with hR9
    have hdd : ∀ p ∈ S, 0 ≤ (∑ j ∈ SizeData₂.lifts D, ∑ s ∈ D.host.TT, askG X a b p j s) ∧
        (∑ j ∈ SizeData₂.lifts D, ∑ s ∈ D.host.TT, askG X a b p j s) ≤ (D.R.m : ℝ) * ((D.host.TT.card : ℝ) *
        (if (p : ℝ) < L.sc.X'' D.R.n * (1 + thS L) then thW D L.sc * L.sc.w'' D.R.n + L.Sc else 0)) := by
      intro p hp
      have hpX := (hS p hp).2.2
      constructor
      · exact Finset.sum_nonneg (fun j hj => Finset.sum_nonneg (fun s hs => (ask_bounds P X h p (hS p hp).1 j hj s hs).1))
      · have hj : ∀ j ∈ SizeData₂.lifts D, ∑ s ∈ D.host.TT, askG X a b p j s ≤ (D.host.TT.card : ℝ) *
            (if (p : ℝ) < L.sc.X'' D.R.n * (1 + thS L) then thW D L.sc * L.sc.w'' D.R.n + L.Sc else 0) := by
          intro j hjl
          rw [← nsmul_eq_mul]
          apply Finset.sum_le_card_nsmul
          intro s hs
          exact ask_high P X h p hpX j hjl s hs
        have hs := Finset.sum_le_card_nsmul _ _ _ hj
        rw [lifts_card, nsmul_eq_mul] at hs
        exact hs
    have hpt : ∀ p ∈ S, Real.log p * (∑ j ∈ SizeData₂.lifts D, ∑ s ∈ D.host.TT, askG X a b p j s) ≤
        (if p ∈ R9 then (1 : ℝ) else 0) * (Real.log (2 * L.sc.X'' D.R.n) *
          ((D.R.m : ℝ) * (D.host.TT.card : ℝ) * (thW D L.sc * L.sc.w'' D.R.n + L.Sc))) := by
      intro p hp
      have hpX := (hS p hp).2.2
      obtain ⟨hd0, hd⟩ := hdd p hp
      have hl : 0 ≤ Real.log p := Real.log_natCast_nonneg p
      by_cases hlt : (p : ℝ) < L.sc.X'' D.R.n * (1 + thS L)
      · rw [if_pos hlt] at hd
        have hmem : p ∈ R9 := by
          rw [hR9]
          refine Finset.mem_Ioc.2 ⟨(Nat.floor_lt (by linarith)).2 hpX, ?_⟩
          exact_mod_cast le_trans hlt.le (Nat.le_ceil _)
        rw [if_pos hmem, one_mul]
        have h1 : (∑ j ∈ SizeData₂.lifts D, ∑ s ∈ D.host.TT, askG X a b p j s) ≤
            (D.R.m : ℝ) * (D.host.TT.card : ℝ) * (thW D L.sc * L.sc.w'' D.R.n + L.Sc) := by linarith
        have h2 : Real.log p ≤ Real.log (2 * L.sc.X'' D.R.n) :=
          Real.log_le_log (by linarith) (by nlinarith)
        exact mul_le_mul h2 h1 hd0 hl2
      · rw [if_neg hlt] at hd
        have h1 : (∑ j ∈ SizeData₂.lifts D, ∑ s ∈ D.host.TT, askG X a b p j s) = 0 := le_antisymm (by linarith) hd0
        rw [h1, mul_zero]
        split_ifs
        · rw [one_mul]; exact hcoef
        · rw [zero_mul]
    refine le_trans (Finset.sum_le_sum hpt) ?_
    rw [← Finset.sum_mul]
    have b9 : ∑ p ∈ S, (if p ∈ R9 then (1 : ℝ) else 0) ≤ L.sc.X'' D.R.n * thS L + 2 := by
      refine le_trans (sum_ite_mem_le (fun _ => (1 : ℝ)) (fun _ _ => zero_le_one)) ?_
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hR9, Nat.card_Ioc]
      have hle : ⌊L.sc.X'' D.R.n⌋₊ ≤ ⌈L.sc.X'' D.R.n * (1 + thS L)⌉₊ :=
        le_trans (Nat.floor_le_floor (by nlinarith)) (Nat.floor_le_ceil _)
      rw [Nat.cast_sub hle]
      have h1 := Nat.ceil_lt_add_one (mul_nonneg (by linarith) (by linarith) : 0 ≤ L.sc.X'' D.R.n * (1 + thS L))
      have h2 := Nat.lt_floor_add_one (L.sc.X'' D.R.n)
      linarith
    refine le_trans (mul_le_mul_of_nonneg_right b9 hcoef) ?_
    have e1 := mul_le_mul_of_nonneg_left N.t9 hM
    linarith
  · refine le_trans (sum_le_count S (L.sc.X'' D.R.n) (c1 L C) (by linarith) (first_constant_nonneg L C hC) _ hS (fun p hp => ?_)) N.t1
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (hS p hp).1.one_lt
    have hl : 0 < Real.log p := Real.log_pos hp1
    apply le_of_eq
    unfold c1 Real.logb
    field_simp
  · exact le_trans (sum_le_count S (L.sc.X'' D.R.n) (cfl D L.sc C) (by linarith) (cfl_nonneg D L.sc C hC) _ hS
      (fun p hp => (fl_bounds D L.sc C hC p (hS p hp).1).2)) N.t1'
end Formalism.MainNotions.AuxBlock8.Pf.G5
