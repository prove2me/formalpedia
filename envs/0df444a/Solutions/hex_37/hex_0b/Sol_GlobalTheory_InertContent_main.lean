-- Prove2me | solution 1 for GlobalTheory.InertContent.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T18:28:40.439008+00:00
-- url     : https://prove2.me/submissions/a941d1d8-59af-4c38-8db1-9746dda6942f

import Mathlib
import Definitions.hex_36.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_Jets_DepthNumbersThresholdEq
import Definitions.hex_09.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_OddLevelBlockBoundAttainedStatement
import Definitions.hex_ba.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_LevelsUsedBalancedValueOrbitSumsStatement
import Definitions.hex_b4.hex_70.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FlowProgrammeBoundsAndLowLevelOptimumStatement
import Definitions.hex_43.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsGoodIntegerPlanLowLevelsBoundStatement
import Definitions.hex_e5.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_InertPrimeValueLePlanBlocksStatement
import Definitions.hex_a4.hex_89.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_InertPrimeDepthContentBoundProof
import Theorems.hex_97.hex_7a.Thm_GlobalTheory_InertContent_sum_reps
import Theorems.hex_24.hex_be.Thm_GlobalTheory_InertContent_one_le_log
import Theorems.hex_57.hex_3f.Thm_P2M_GlobalTheory_InertContent_mono_res__var_e7252de8ca97
import Theorems.hex_59.hex_5f.Thm_GlobalTheory_InertContent_inv_le
import Theorems.hex_08.hex_25.Thm_GlobalTheory_InertContent_orbit
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_4a.hex_f2.Thm_Formalism_L2_FormalSeriesBounds_Cart_Good_bound
import Theorems.hex_66.hex_bd.Thm_Formalism_LatticeIndexTer_one_le_log
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a0.hex_3a.Thm_GlobalTheory_LevelsOrbits_sum_reps
import Theorems.hex_35.hex_08.Thm_GlobalTheory_RowLaw_GoodPair_ee_one
import Theorems.hex_90.hex_88.Thm_GlobalTheory_RowLaw_GoodPair_ee_zero
import Theorems.hex_8b.hex_d0.Thm_GlobalTheory_T_inertPrime_value_le_planBlocks
import Theorems.hex_3f.hex_7d.Thm_GlobalTheory_T_levelsUsed_balancedValue_orbitSums
import Theorems.hex_ae.hex_04.Thm_GlobalTheory_T_oddLevelBlock_bound_attained
import Theorems.hex_67.hex_b0.Thm_P2M_GlobalTheory_MinorShiftJet_mono_res__var_7bea793731d9
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1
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
attribute [local simp] GlobalTheory.RowLaw.GoodPair.ee_one
attribute [local simp] GlobalTheory.RowLaw.GoodPair.ee_zero
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt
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
open Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.UnitaryBoundIntegral Formalism.L2.DIV Formalism.L2.Pj Formalism.BasicNotions GlobalTheory.GoodDepth NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped BigOperators
open GlobalTheory GlobalTheory.InertContent
namespace GlobalTheory.InertContent
theorem _root_.solution : InertBd := by
  intro C1 hC1
  refine ⟨3535 + 6 * C1, by positivity, ?_⟩
  intro P l hP _ hl Pk
  classical
  have hk : P.m + 3 ≤ P.k := hP.mk_le
  have hm := hP.m_pos
  have dg := Pk.deg
  have hE : 0 ≤ C1 * P.SE := mul_nonneg hC1 hP.SE_nonneg
  have key : ∀ z, ∃ p : Plan l P.d (RF.alongOrb P z Pk.W), z ∈ Pk.Z →
      (∀ a i, i0 P.k l ≤ i → p.y a i = 0) ∧
      (∀ a i, p.y a i ≠ 0 → (RF.GlobalTheory.bi (RF.bg a) a i (p.y a i)).Attains (Pk.R.X z) (Pk.R.F z)
        (RF.blockBd l (P.k - 1) P.m i (p.y a i))) ∧
      Pk.T * p.bound (P.k - 1) P.m ≤ Fnum l P.d (fun a => ((P.k : ℝ) - 1) * RF.alongOrb P z P.w a) +
        (32 * Real.log P.k * P.m / l + P.k * thl P.k l) * (∑ a, RF.alongOrb P z P.w a) +
        P.d * (4 * P.k * (C1 * P.SE) / l + 3535 * Pk.T * ((P.k : ℝ) - 1) ^ 3 * Real.log P.k ^ 2) := by
    intro z
    by_cases hz : z ∈ Pk.Z
    · have hG : ∀ a, ∀ i ∈ oddLevels P.d, i < i0 P.k l → Windows (S0 l (i0 P.k l) (P.k - 1))
          {y | (RF.GlobalTheory.bi (RF.bg a) a i y).Attains (Pk.R.X z) (Pk.R.F z) (RF.blockBd l (P.k - 1) P.m i y)} := by
        intro a i hi hi0
        have halt := Pk.alt z hz
        obtain ⟨hi1, hi2⟩ := Finset.mem_filter.1 hi
        have hbig : (Pk.R.X z).big (RF.bg a) a := by
          unfold RF.bg
          split_ifs with h
          · exact (halt.2 a).2 h
          · have := ((Pk.R.X z).big_compl 0 a).2 (fun hb => h ((halt.2 a).1 hb))
            simpa using this
        have hW := GlobalTheory.T.oddLevelBlock_bound_attained.2 Pk.R.C Pk.R.V P.d (Pk.R.I z) (Pk.R.J z) (Pk.R.X z) (Pk.R.F z) halt
          (by rw [Pk.R.hVl]; exact hl) (by rw [(Pk.R.hn z).1]; omega) (RF.bg a) a hbig i hi2 (Finset.mem_range.1 hi1)
        rw [Pk.R.hVl, (Pk.R.hn z).1, (Pk.R.hn z).2] at hW
        refine ⟨hW.1, fun Y0 => ?_⟩
        obtain ⟨y, hy, h1, h2⟩ := hW.2 Y0
        have := mono_resι_var l (P.k - 1) hi0.le
        exact ⟨y, hy, h1, by omega⟩
      obtain ⟨p, hp⟩ := orbit l P.d hl P.m P.k hk hm (RF.alongOrb P z Pk.W) (RF.alongOrb P z P.w) Pk.T Pk.θ0 (C1 * P.SE)
        dg.T_one (fun a => dg.w_pos _) (fun a => dg.TW_lo _) (fun a => dg.TW_hi _) hE dg.th_rng dg.th_m _ hG
      exact ⟨p, fun _ => hp⟩
    · exact ⟨Plan.triv _ _ _, fun h => absurd h hz⟩
  choose p hp using key
  have hν := GlobalTheory.T.inertPrime_value_le_planBlocks P l C1 hP hl Pk p (fun z hz => (hp z hz).1) (fun z hz => (hp z hz).2.1)
  have hT0 : 0 < Pk.T := by linarith [dg.T_one]
  have h1 := mul_le_mul_of_nonneg_left hν hT0.le
  rw [mul_add, Finset.mul_sum] at h1
  have h2 := Finset.sum_le_sum fun z hz => (hp z hz).2.2
  have s1 : ∑ z ∈ Pk.Z, ∑ a, RF.alongOrb P z P.w a = ∑ z, P.w z := sum_reps P Pk.Z Pk.hZ P.w
  have s2 : ∑ z ∈ Pk.Z, (P.d : ℝ) = P.f := by
    have := sum_reps P Pk.Z Pk.hZ (fun _ => 1)
    simpa [ZMod.card, hP.card] using this
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum Pk.Z (fun z => ∑ a, RF.alongOrb P z P.w a),
    ← Finset.sum_mul, s1, s2] at h2
  have hk' : (P.m : ℝ) + 3 ≤ P.k := by exact_mod_cast hk
  have hm' : (1 : ℝ) ≤ P.m := by exact_mod_cast hm
  have hL : 1 ≤ Real.log P.k := one_le_log (by linarith)
  have hth : 0 ≤ thl P.k l := by
    rw [(GlobalTheory.T.levelsUsed_balancedValue_orbitSums.1 P.k l (by omega) (by omega)).2.2.2]; positivity
  have hA0 : 0 ≤ ∑ z, P.w z := Finset.sum_nonneg fun z _ => (dg.w_pos z).le
  have hSE := hP.SE_nonneg
  have hN : 0 ≤ (P.k : ℝ) - 1 := by linarith
  have hr : Pk.T * (Pk.rest / ((l : ℝ) - 1)) ≤ 2 * C1 * (P.f * P.k * P.SE / l) := by
    calc Pk.T * (Pk.rest / ((l : ℝ) - 1)) = Pk.T * Pk.rest * ((l : ℝ) - 1)⁻¹ := by ring
      _ ≤ C1 * (P.f * P.k * P.SE) * (2 * (l : ℝ)⁻¹) := by
        have h5 : (5 : ℝ) ≤ l := by exact_mod_cast hl
        exact mul_le_mul dg.rest_le (inv_le hl).1 (inv_nonneg.2 (by linarith)) (by positivity)
      _ = _ := by ring
  have a1 : 0 ≤ Real.log P.k * P.m * (∑ z, P.w z) / l := by positivity
  have a2 : 0 ≤ P.f * P.k * P.SE / l := by positivity
  have a3 : 0 ≤ P.k * thl P.k l * (∑ z, P.w z) := by positivity
  have a4 : 0 ≤ Pk.T * P.f * ((P.k : ℝ) - 1) ^ 3 * Real.log P.k ^ 2 := by positivity
  have e : (32 * Real.log P.k * P.m / l + P.k * thl P.k l) * (∑ z, P.w z) +
      P.f * (4 * P.k * (C1 * P.SE) / l + 3535 * Pk.T * ((P.k : ℝ) - 1) ^ 3 * Real.log P.k ^ 2) =
      32 * (Real.log P.k * P.m * (∑ z, P.w z) / l) + P.k * thl P.k l * (∑ z, P.w z) +
      4 * C1 * (P.f * P.k * P.SE / l) + 3535 * (Pk.T * P.f * ((P.k : ℝ) - 1) ^ 3 * Real.log P.k ^ 2) := by ring
  rw [add_assoc, e] at h2
  unfold errB
  have b1 := mul_nonneg hC1 a1
  have b3 := mul_nonneg hC1 a3
  have b4 := mul_nonneg hC1 a4
  have b2 := mul_nonneg hC1 a2
  linarith only [h1, h2, hr, a1, a2, a3, a4, b1, b2, b3, b4]
end GlobalTheory.InertContent
