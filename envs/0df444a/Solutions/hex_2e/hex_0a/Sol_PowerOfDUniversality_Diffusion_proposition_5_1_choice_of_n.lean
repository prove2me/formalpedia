-- Prove2me | solution 1 for PowerOfDUniversality.Diffusion.proposition_5_1_choice_of_n
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T08:15:18.040802+00:00
-- url     : https://prove2.me/submissions/2743b82a-0d88-449b-8c1e-f084db3125a1

import Mathlib

open Filter Topology


theorem solution (d : ℕ → ℕ)
    (hd : Tendsto (fun N : ℕ => (d N : ℝ) / (Real.sqrt N * Real.log N)) atTop atTop) :
    Tendsto (fun N : ℕ => ((N : ℝ) * Real.log N / d N) / Real.sqrt N) atTop (𝓝 0) ∧
    Tendsto (fun N : ℕ => Real.sqrt N * (1 - ((N : ℝ) * Real.log N / d N) / N) ^ d N)
      atTop (𝓝 0) := by
  -- eventually: N ≥ 3, d N / (√N log N) ≥ 1
  have hev : ∀ᶠ N : ℕ in atTop, 3 ≤ N ∧ 1 ≤ (d N : ℝ) / (Real.sqrt N * Real.log N) :=
    (eventually_ge_atTop 3).and (hd.eventually_ge_atTop 1)
  constructor
  · have h1 := hd.inv_tendsto_atTop
    refine h1.congr' ?_
    filter_upwards [hev] with N ⟨hN3, hge⟩
    have hN : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hs : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
    have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hdpos : (0 : ℝ) < d N := by
      by_contra h
      push Not at h
      have : (d N : ℝ) / (Real.sqrt N * Real.log N) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg h (by positivity)
      linarith
    simp only [Pi.inv_apply]
    rw [inv_div]
    rw [show (N : ℝ) * Real.log N / d N / Real.sqrt N = (N / Real.sqrt N) * Real.log N / d N by ring,
      Real.div_sqrt]
  · -- squeeze: 0 ≤ f N ≤ 1/√N
    have hlim : Tendsto (fun N : ℕ => 1 / Real.sqrt N) atTop (𝓝 0) := by
      have : Tendsto (fun N : ℕ => Real.sqrt N) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      have h2 := this.inv_tendsto_atTop
      refine h2.congr' (Eventually.of_forall fun N => ?_)
      simp [one_div]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards [hev] with N ⟨hN3, hge⟩
      have hN : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
      have hs : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
      have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
      have hdpos : (0 : ℝ) < d N := by
        by_contra h
        push Not at h
        have : (d N : ℝ) / (Real.sqrt N * Real.log N) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg h (by positivity)
        linarith
      have hx : ((N : ℝ) * Real.log N / d N) / N = Real.log N / d N := by
        field_simp
      have hle : Real.log N ≤ d N := by
        rw [le_div_iff₀ (by positivity)] at hge
        have h1 : 1 ≤ Real.sqrt N := by
          rw [Real.one_le_sqrt]; exact_mod_cast (by omega : 1 ≤ N)
        nlinarith
      rw [hx]
      have : 0 ≤ 1 - Real.log N / d N := by
        rw [sub_nonneg, div_le_one hdpos]; exact hle
      positivity
    · filter_upwards [hev] with N ⟨hN3, hge⟩
      have hN : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
      have hs : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
      have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
      have hdpos : (0 : ℝ) < d N := by
        by_contra h
        push Not at h
        have : (d N : ℝ) / (Real.sqrt N * Real.log N) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg h (by positivity)
        linarith
      have hx : ((N : ℝ) * Real.log N / d N) / N = Real.log N / d N := by
        field_simp
      have hle : Real.log N ≤ d N := by
        rw [le_div_iff₀ (by positivity)] at hge
        have h1 : 1 ≤ Real.sqrt N := by
          rw [Real.one_le_sqrt]; exact_mod_cast (by omega : 1 ≤ N)
        nlinarith
      rw [hx]
      have h0 : 0 ≤ 1 - Real.log N / d N := by
        rw [sub_nonneg, div_le_one hdpos]; exact hle
      -- (1 - x) ≤ exp(-x)
      have hexp : (1 - Real.log N / d N) ^ d N ≤ Real.exp (-(Real.log N / d N)) ^ d N := by
        apply pow_le_pow_left₀ h0
        have := Real.add_one_le_exp (-(Real.log N / d N))
        linarith
      have hexp2 : Real.exp (-(Real.log N / d N)) ^ d N = 1 / N := by
        rw [← Real.exp_nat_mul]
        have : (d N : ℝ) * -(Real.log N / d N) = - Real.log N := by
          field_simp
        rw [this, Real.exp_neg, Real.exp_log hN, one_div]
      calc Real.sqrt N * (1 - Real.log N / d N) ^ d N ≤ Real.sqrt N * (1 / N) := by
            apply mul_le_mul_of_nonneg_left (hexp.trans hexp2.le) hs.le
        _ = 1 / Real.sqrt N := by
            rw [show Real.sqrt N * (1 / N) = Real.sqrt N / N by ring, Real.sqrt_div_self']

