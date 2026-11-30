-- Prove2me | solution 1 for Formalism.MainNotions.G.TopChoiceBounds.order_statement_at_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:48:14.811127+00:00
-- url     : https://prove2.me/submissions/acbd9c13-7b57-43bd-a073-02c4a442cb58

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_ae.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_CornerGLContinuity
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Definitions.hex_da.hex_0a.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionLemmaBaseLevel
import Definitions.hex_1b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_TableLineDegreeFive
import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
import Theorems.hex_b3.hex_54.Thm_Formalism_MainNotions_G_TopChoiceBounds_scaled_upper_length_eq
import Theorems.hex_d1.hex_a4.Thm_Formalism_BasicNotions_Ranks_two_pow_le_n
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_61.hex_57.Thm_Formalism_G0_AllButLESmithP_key
import Theorems.hex_89.hex_2b.Thm_Formalism_G0_TopsConditionalProbabilityWindows_key
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_d5.hex_31.Thm_Formalism_HC_Frame_ord_le_o_mul_two_pow
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.TopChoiceBounds
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.MainNotions
namespace Formalism.MainNotions.G.TopChoiceBounds
theorem _root_.solution {D : D7} (L : SizeData₂ D) (C₄ : ℝ) (h4 : UnusedSlot33.Conclusion4 D C₄) (hN : SizeN L)
    (h1 : 8 * Real.log L.sc.x ≤ L.sc.x ^ (L.sc.eps / 3))
    (h2 : 4 * |C₄| ≤ L.sc.x ^ (19 * L.sc.eps / 300)) : CornerGLContinuity.OrdersSmallPrimeBound D L := by
  classical
  obtain ⟨_, _, _, h4⟩ := h4
  obtain ⟨hN1, hN2⟩ := hN
  set x := L.sc.x with hxdef
  set ε := L.sc.eps with hεdef
  have hx1 : 1 < x := L.sc.one_lt_alt
  have hx0 : 0 < x := lt_trans one_pos hx1
  have hε : 0 < ε := L.sc.eps_pos
  have hε2 : ε < 1 / 52 := L.sc.eps_lt
  have hlx : 0 < Real.log x := Real.log_pos hx1
  have hθ : szTh L = ε / 100 := rfl
  rw [hθ] at hN1 hN2
  have hn0 : (0 : ℝ) < D.R.n := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hN1
  have hnN : 0 < D.R.n := by exact_mod_cast hn0
  have hn1 : (1 : ℝ) ≤ D.R.n := by exact_mod_cast hnN
  have hJ : (1 : ℝ) ≤ x ^ (ε / 4) := Real.one_le_rpow hx1.le (by positivity)
  have key := h4 (x ^ (ε / 4)) hJ (L.sc.X'' D.R.n)
  unfold CornerGLContinuity.OrdersSmallPrimeBound
  refine le_trans (le_trans ?_ key) ?_
  · apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
      obtain ⟨a1, a2, a3, a4⟩ := hp
      exact ⟨lt_of_lt_of_le a1 (Nat.ceil_le_floor_add_one _), a2, a3, a4.le⟩
    · intro p _ _
      exact div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
  ·
    have hX' : Real.log L.sc.X' = x ^ (ε / 3) := by unfold Scale.X'; exact Real.log_exp _
    have hX'0 : 0 < L.sc.X' := by unfold Scale.X'; exact Real.exp_pos _
    have hlogn : Real.log D.R.n ≤ (2 + 8 * ε + ε / 100) * Real.log x := by
      rw [← Real.log_rpow hx0]
      exact Real.log_le_log hn0 hN2
    have hlogn0 : 0 ≤ Real.log D.R.n := Real.log_nonneg hn1
    have hB0 : 0 ≤ x ^ (ε / 3) := Real.rpow_nonneg hx0.le _
    have hno : (D.R.n : ℝ) ≤ (D.R.o : ℝ) * ((2 ^ D.R.e : ℕ) : ℝ) := by
      exact_mod_cast D.R.toFrame.ord_le_o_mul_two_pow
    have hmn : ((2 ^ D.R.e : ℕ) : ℝ) ≤ (D.R.n : ℝ) := by exact_mod_cast D.R.two_pow_le_n
    have hm1 : (1 : ℝ) ≤ ((2 ^ D.R.e : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
    generalize ((2 ^ D.R.e : ℕ) : ℝ) = m at hno hmn hm1 ⊢
    have hm0 : 0 < m := lt_of_lt_of_le one_pos hm1
    have hlogm : Real.log m ≤ Real.log D.R.n := Real.log_le_log hm0 hmn
    have hlogm0 : 0 ≤ Real.log m := Real.log_nonneg hm1
    have hmlo : x ^ (2 + 8 * ε - ε / 50) ≤ m := by
      have hx100 : 0 < x ^ (ε / 100) := Real.rpow_pos_of_pos hx0 _
      have ho : (D.R.o : ℝ) ≤ x ^ (ε / 100) := L.o_tie
      have e1 : x ^ (2 + 8 * ε - ε / 100) = x ^ (ε / 100) * x ^ (2 + 8 * ε - ε / 50) := by
        rw [← Real.rpow_add hx0]
        congr 1
        ring
      have h5 : x ^ (ε / 100) * x ^ (2 + 8 * ε - ε / 50) ≤ x ^ (ε / 100) * m :=
        e1 ▸ hN1.trans (hno.trans (mul_le_mul_of_nonneg_right ho hm0.le))
      exact le_of_mul_le_mul_left h5 hx100
    have hLg : Real.log (m * L.sc.X'' D.R.n) =
        Real.log m + (Real.log x + Real.log D.R.n + x ^ (ε / 3)) := by
      rw [scaled_upper_length_eq L.sc D.R.n hnN, Real.log_mul hm0.ne' (by positivity), Real.log_mul (by positivity) hX'0.ne',
        Real.log_mul hx0.ne' hn0.ne', hX']
    have hLg0 : 0 ≤ Real.log (m * L.sc.X'' D.R.n) := by rw [hLg]; positivity
    have hLg1 : Real.log (m * L.sc.X'' D.R.n) ≤ 2 * x ^ (ε / 3) := by
      rw [hLg]
      have : (2 + 8 * ε + ε / 100) * Real.log x ≤ 3 * Real.log x := by
        apply mul_le_mul_of_nonneg_right _ hlx.le
        linarith
      linarith
    have hsq : Real.log (m * L.sc.X'' D.R.n) ^ 2 ≤ (2 * x ^ (ε / 3)) ^ 2 :=
      pow_le_pow_left₀ hLg0 hLg1 2
    have hA0 : 0 ≤ x ^ (ε / 4) := Real.rpow_nonneg hx0.le _
    have hN00 : 0 < x ^ (2 + 8 * ε - ε / 50) := Real.rpow_pos_of_pos hx0 _
    have s1 : C₄ * x ^ (ε / 4) * Real.log (m * L.sc.X'' D.R.n) ^ 2 ≤
        |C₄| * x ^ (ε / 4) * (2 * x ^ (ε / 3)) ^ 2 := by
      apply mul_le_mul _ hsq (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right (le_abs_self _) hA0
    have s2 : C₄ * x ^ (ε / 4) * Real.log (m * L.sc.X'' D.R.n) ^ 2 / m ≤
        |C₄| * x ^ (ε / 4) * (2 * x ^ (ε / 3)) ^ 2 / x ^ (2 + 8 * ε - ε / 50) := by
      calc _ ≤ |C₄| * x ^ (ε / 4) * (2 * x ^ (ε / 3)) ^ 2 / m := by gcongr
        _ ≤ _ := by gcongr
    refine le_trans s2 ?_
    have e : x ^ (-hG L.sc + ε) =
        x ^ (19 * ε / 300) * (x ^ (ε / 4) * (x ^ (ε / 3)) ^ 2 / x ^ (2 + 8 * ε - ε / 50)) := by
      rw [← Real.rpow_natCast (x ^ (ε / 3)) 2, ← Real.rpow_mul hx0.le, ← Real.rpow_add hx0, ← Real.rpow_sub hx0,
        ← Real.rpow_add hx0]
      congr 1
      unfold hG
      push_cast
      ring
    rw [e]
    have : |C₄| * x ^ (ε / 4) * (2 * x ^ (ε / 3)) ^ 2 / x ^ (2 + 8 * ε - ε / 50) =
        (4 * |C₄|) * (x ^ (ε / 4) * (x ^ (ε / 3)) ^ 2 / x ^ (2 + 8 * ε - ε / 50)) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
end Formalism.MainNotions.G.TopChoiceBounds
