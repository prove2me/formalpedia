-- Prove2me | solution 1 for CarbonPricingTraffic.corollary_4_3_factor_sublinear
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:10:04.045118+00:00
-- url     : https://prove2.me/submissions/7d595b3a-5fa6-427c-91d1-54413c6a81cd

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

open CarbonPricingTraffic in
theorem solution :
    (∀ d : ℝ, 0 < d → 1 / (1 - betaFn d) ≤ 1 + d / Real.log (d + 1)) ∧
      Filter.Tendsto (fun d : ℝ => (1 / (1 - betaFn d)) / d) Filter.atTop (nhds 0) := by
  have bound : ∀ d : ℝ, 0 < d → 0 < 1 - betaFn d ∧ 0 ≤ betaFn d ∧
      1 / (1 - betaFn d) ≤ 1 + d / Real.log (d + 1) := by
    intro d hd
    have hd0 : d ≠ 0 := hd.ne'
    have hpos : (0 : ℝ) < d + 1 := by linarith
    have hL : 0 < Real.log (d + 1) := Real.log_pos (by linarith)
    set u := Real.log (d + 1) / d with hu
    have hu0 : 0 < u := div_pos hL hd
    have hexp : (d + 1) / d = 1 + 1 / d := by field_simp
    have hpow : (d + 1) ^ ((d + 1) / d) = (d + 1) * Real.exp u := by
      rw [hexp, Real.rpow_add hpos, Real.rpow_one, Real.rpow_def_of_pos hpos, hu]
      congr 2; ring
    have hβ : betaFn d = d / ((d + 1) * Real.exp u) := by
      unfold betaFn; rw [if_neg hd0, hpow]
    have heu : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
    have hE : 0 < Real.exp u := Real.exp_pos u
    -- `β ≤ 1/(1+u)`
    have hβle : betaFn d ≤ 1 / (1 + u) := by
      rw [hβ, div_le_div_iff₀ (by positivity) (by linarith)]
      nlinarith [mul_le_mul_of_nonneg_left heu hpos.le]
    have h1u : 1 / (1 + u) < 1 := by rw [div_lt_one (by linarith)]; linarith
    have hgap : u / (1 + u) ≤ 1 - betaFn d := by
      have : u / (1 + u) = 1 - 1 / (1 + u) := by field_simp; ring
      linarith
    have hgap0 : 0 < u / (1 + u) := by positivity
    refine ⟨lt_of_lt_of_le hgap0 hgap, by rw [hβ]; positivity, ?_⟩
    calc 1 / (1 - betaFn d) ≤ 1 / (u / (1 + u)) :=
          one_div_le_one_div_of_le hgap0 hgap
      _ = 1 + d / Real.log (d + 1) := by
          rw [hu]; field_simp; ring
  refine ⟨fun d hd => (bound d hd).2.2, ?_⟩
  -- squeeze between `0` and `1/d + 1/log(d+1)`
  have hlog : Filter.Tendsto (fun d : ℝ => Real.log (d + 1)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp (Filter.tendsto_atTop_add_const_right _ 1 Filter.tendsto_id)
  have hup : Filter.Tendsto (fun d : ℝ => d⁻¹ + (Real.log (d + 1))⁻¹) Filter.atTop (nhds 0) := by
    simpa using tendsto_inv_atTop_zero.add hlog.inv_tendsto_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop 0] with d hd
    have := (bound d hd).1
    positivity
  · filter_upwards [Filter.eventually_gt_atTop 0] with d hd
    obtain ⟨-, -, hb⟩ := bound d hd
    have hL : 0 < Real.log (d + 1) := Real.log_pos (by linarith)
    calc 1 / (1 - betaFn d) / d ≤ (1 + d / Real.log (d + 1)) / d :=
          div_le_div_of_nonneg_right hb hd.le
      _ = d⁻¹ + (Real.log (d + 1))⁻¹ := by field_simp
