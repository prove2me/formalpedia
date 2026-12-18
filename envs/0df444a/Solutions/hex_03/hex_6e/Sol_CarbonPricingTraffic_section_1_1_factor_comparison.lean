-- Prove2me | solution 1 for CarbonPricingTraffic.section_1_1_factor_comparison
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:07:27.570594+00:00
-- url     : https://prove2.me/submissions/4ad0e7e0-ad67-4d27-8448-d6948da494ff

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

open CarbonPricingTraffic in
theorem solution (d : ℝ) (hd : 0 ≤ d) :
    1 ≤ 1 / (1 - betaFn d) ∧ 1 / (1 - betaFn d) ≤ d + 1 ∧
      (0 < d → 1 / (1 - betaFn d) < d + 1) ∧ betaFn 1 = 1 / 4 ∧ 1 / (1 - betaFn 1) = 4 / 3 := by
  have hb1 : betaFn 1 = 1 / 4 := by
    unfold betaFn
    norm_num
  -- the key estimate for `d > 0`: `0 ≤ β(d) < d/(d+1)`
  have key : ∀ d : ℝ, 0 < d → 0 ≤ betaFn d ∧ betaFn d < d / (d + 1) := by
    intro d hd
    have hd0 : d ≠ 0 := hd.ne'
    have h1 : (1 : ℝ) < d + 1 := by linarith
    have hpos : (0 : ℝ) < d + 1 := by linarith
    have hexp : (d + 1) / d = 1 + 1 / d := by field_simp
    have hs : 1 < (d + 1) ^ (1 / d) := Real.one_lt_rpow h1 (by positivity)
    have hpow : (d + 1) ^ ((d + 1) / d) = (d + 1) * (d + 1) ^ (1 / d) := by
      rw [hexp, Real.rpow_add hpos, Real.rpow_one]
    unfold betaFn
    rw [if_neg hd0, hpow]
    refine ⟨by positivity, ?_⟩
    rw [div_lt_div_iff₀ (by positivity) hpos]
    nlinarith [mul_lt_mul_of_pos_left hs (mul_pos hd hpos)]
  have hstrict : 0 < d → 1 / (1 - betaFn d) < d + 1 := by
    intro hd'
    obtain ⟨h0, hlt⟩ := key d hd'
    have hpos : (0 : ℝ) < d + 1 := by linarith
    have h2 : 1 / (d + 1) < 1 - betaFn d := by
      have : d / (d + 1) = 1 - 1 / (d + 1) := by field_simp; ring
      linarith
    have h3 : 0 < 1 - betaFn d := lt_trans (by positivity) h2
    rw [div_lt_iff₀ h3]
    have := (div_lt_iff₀ hpos).1 h2
    linarith
  refine ⟨?_, ?_, hstrict, hb1, by rw [hb1]; norm_num⟩
  · rcases hd.lt_or_eq with hd' | hd'
    · obtain ⟨h0, hlt⟩ := key d hd'
      have hlt1 : d / (d + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
      have h3 : 0 < 1 - betaFn d := by linarith
      rw [le_div_iff₀ h3]; linarith
    · subst hd'; simp [betaFn]
  · rcases hd.lt_or_eq with hd' | hd'
    · exact (hstrict hd').le
    · subst hd'; simp [betaFn]
