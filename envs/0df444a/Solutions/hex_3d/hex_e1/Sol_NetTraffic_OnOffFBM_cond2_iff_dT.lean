-- Prove2me | solution 1 for NetTraffic.OnOffFBM.cond2_iff_dT
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:38:54.856697+00:00
-- url     : https://prove2.me/submissions/e0285c10-29a8-47d2-9d8a-1ace3f71325f

import Mathlib
import Definitions.hex_bc.hex_24.Def_NetTraffic_OnOffFBM_Setting

open MeasureTheory Filter Topology NetTraffic.OnOffFBM

private lemma tail_zero (F : Measure ℝ) : Tendsto (Fbar F) atTop (𝓝 0) := by
  simpa [setIntegral_const] using!
    (tendsto_integral_Ioi_zero (μ := F) (f := fun _ => (1 : ℝ))
      (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop))

private lemma lower_quantile (F : Measure ℝ) [IsProbabilityMeasure F] {t x : ℝ}
    (ht : 0 ≤ t) (hx : 1 < t * Fbar F x) : x ≤ b F t := by
  have hz := (tail_zero F).const_mul t
  rw [mul_zero] at hz
  obtain ⟨y, hy, hy'⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (hz.eventually (gt_mem_nhds zero_lt_one))).exists
  unfold b
  refine le_csInf ?_ ?_
  · exact ⟨y, hy, hy'.le⟩
  rintro z ⟨_, hz'⟩
  by_contra! h
  exact hx.not_ge ((mul_le_mul_of_nonneg_left
    (measureReal_mono (μ := F) (Set.Ioi_subset_Ioi h.le)) ht).trans hz')

theorem solution
    (Fon Foff : Measure ℝ) [IsProbabilityMeasure Fon] [IsProbabilityMeasure Foff]
    (α αoff : ℝ) (hF : HeavyTails Fon Foff α αoff)
    (M : ℝ → ℕ) (hM : SourceCount M) :
    (Condition2 Fon M ↔ Tendsto (fun T => T / dT Fon α M T) atTop (𝓝 0)) ∧
      ∀ T : ℝ, 0 < T → dT Fon α M T / T = Real.sqrt ((M T : ℝ) * T * Fbar Fon T) := by
  have scale (T : ℝ) (hT : 0 < T) :
      dT Fon α M T / T = Real.sqrt ((M T : ℝ) * T * Fbar Fon T) := by
    unfold dT Lsv
    rw [← mul_assoc, ← Real.rpow_add hT, sub_add_cancel,
      show T ^ (3 : ℝ) = T ^ (3 : ℕ) by norm_cast,
      show T ^ 3 * Fbar Fon T * (M T : ℝ) = T ^ 2 * ((M T : ℝ) * T * Fbar Fon T) by ring,
      Real.sqrt_mul (sq_nonneg T), Real.sqrt_sq hT.le, mul_div_cancel_left₀ _ hT.ne']
  refine ⟨?_, scale⟩
  have hpos : ∀ᶠ T in atTop, 0 < Fbar Fon T := by
    filter_upwards [hF.sv_on.1] with T h
    exact lt_of_le_of_ne measureReal_nonneg (fun e => by simp [Lsv, ← e] at h)
  let mass := fun T => (M T : ℝ) * T * Fbar Fon T
  have heq : Condition2 Fon M ↔ Tendsto mass atTop atTop := by
    constructor
    · intro hb
      unfold Condition2 at hb
      apply tendsto_atTop.2
      intro K
      obtain ⟨c, hc, hk⟩ := ((eventually_gt_atTop (0 : ℝ)).and
        ((tendsto_rpow_atTop (show 0 < α by linarith [hF.one_lt])).eventually_ge_atTop
          (2 * K))).exists
      filter_upwards [eventually_gt_atTop (0 : ℝ), hb.eventually_gt_atTop c, hF.sv_on.1,
        (hF.sv_on.2 c hc).eventually (gt_mem_nhds (show (1 : ℝ) < 2 by norm_num))]
        with T hT hbT hL hrat
      have hq : 1 < (M T : ℝ) * T * Fbar Fon (c * T) := by
        by_contra! hn
        exact ((lt_div_iff₀ hT).mp hbT).not_ge
          (csInf_le (show BddBelow {x : ℝ | 0 < x ∧ (M T : ℝ) * T * Fbar Fon x ≤ 1}
            from ⟨0, fun _ hx => hx.1.le⟩) ⟨mul_pos hc hT, hn⟩)
      have hr := (div_lt_iff₀ hL).mp hrat
      unfold Lsv at hr
      rw [Real.mul_rpow hc.le hT.le] at hr
      have hcmp : c ^ α * Fbar Fon (c * T) < 2 * Fbar Fon T := by
        apply lt_of_mul_lt_mul_left _ (Real.rpow_pos_of_pos hT α).le
        linarith only [hr]
      have ha := mul_lt_mul_of_pos_left hq (Real.rpow_pos_of_pos hc α)
      have hb' := mul_le_mul_of_nonneg_left hcmp.le (show 0 ≤ (M T : ℝ) * T by positivity)
      unfold mass
      linarith only [ha, hb', hk]
    · intro hm
      apply tendsto_atTop.2
      intro K
      let c := max K 1
      have hc : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      filter_upwards [eventually_gt_atTop (0 : ℝ), hm.eventually_gt_atTop (2 * c ^ α),
        hF.sv_on.1, (hF.sv_on.2 c hc).eventually (lt_mem_nhds (show (1 : ℝ) / 2 < 1 by norm_num))]
        with T hT hmT hL hrat
      apply le_trans (le_max_left K 1)
      apply (le_div_iff₀ hT).2
      apply lower_quantile Fon (by positivity)
      have hr := (lt_div_iff₀ hL).mp hrat
      unfold Lsv at hr
      rw [Real.mul_rpow hc.le hT.le] at hr
      have hcmp : Fbar Fon T < 2 * c ^ α * Fbar Fon (c * T) := by
        apply lt_of_mul_lt_mul_left _ (Real.rpow_pos_of_pos hT α).le
        linarith only [hr]
      have hb' := mul_le_mul_of_nonneg_left hcmp.le (show 0 ≤ (M T : ℝ) * T by positivity)
      apply lt_of_mul_lt_mul_left _ (Real.rpow_pos_of_pos hc α).le
      unfold mass at hmT
      linarith only [hb', hmT]
  rw [heq]
  constructor
  · intro hm
    refine (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hm)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    change (Real.sqrt (mass T))⁻¹ = _
    unfold mass
    rw [← scale T hT, inv_div]
  · intro h
    have h' : Tendsto (fun T => T / dT Fon α M T) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨h, ?_⟩
      filter_upwards [eventually_gt_atTop (0 : ℝ), hpos, hM.tendsto.eventually_gt_atTop 0]
        with T hT hp hn
      have hd := scale T hT
      change 0 < T / dT Fon α M T
      rw [← inv_div, hd]
      positivity
    refine ((tendsto_pow_atTop (α := ℝ) (n := 2) (by decide)).comp
      (tendsto_inv_nhdsGT_zero.comp h')).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), hpos] with T hT hp
    change ((T / dT Fon α M T)⁻¹) ^ 2 = mass T
    rw [inv_div, scale T hT, Real.sq_sqrt (by positivity)]
