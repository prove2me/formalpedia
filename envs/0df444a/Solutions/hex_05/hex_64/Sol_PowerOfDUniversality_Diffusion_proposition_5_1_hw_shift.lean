-- Prove2me | solution 1 for PowerOfDUniversality.Diffusion.proposition_5_1_hw_shift
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:46:24.828953+00:00
-- url     : https://prove2.me/submissions/fd4d894a-10f3-4d6a-8e9e-843e2bc34ca2

import Mathlib

open Filter Topology

theorem solution (β : ℝ) (lam : ℕ → ℝ) (n : ℕ → ℕ)
    (hHW : Tendsto (fun N : ℕ => ((N : ℝ) - lam N) / Real.sqrt N) atTop (𝓝 β))
    (hn : Tendsto (fun N : ℕ => (n N : ℝ) / Real.sqrt N) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => (((N - n N : ℕ) : ℝ) - lam N) / Real.sqrt ((N - n N : ℕ) : ℝ))
      atTop (𝓝 β) := by
  have hsq : Tendsto (fun N : ℕ => Real.sqrt N) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  -- `n N / N → 0`
  have hratio : Tendsto (fun N : ℕ => (n N : ℝ) / N) atTop (𝓝 0) := by
    have h2 : Tendsto (fun N : ℕ => (n N : ℝ) / Real.sqrt N * (Real.sqrt N)⁻¹) atTop (𝓝 0) := by
      simpa using hn.mul (tendsto_inv_atTop_zero.comp hsq)
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have hs : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN'
    rw [← div_eq_mul_inv, div_div, Real.mul_self_sqrt hN'.le]
  -- eventually `n N < N`
  have hlt : ∀ᶠ N : ℕ in atTop, n N < N := by
    filter_upwards [hratio (Iio_mem_nhds one_pos), eventually_ge_atTop 1] with N hN h1
    have hN' : (0 : ℝ) < N := by exact_mod_cast h1
    rw [Set.mem_preimage, Set.mem_Iio, div_lt_one hN'] at hN
    exact_mod_cast hN
  -- the correction factor `√N / √(N - n) → 1`
  have hfac : Tendsto (fun N : ℕ => Real.sqrt N / Real.sqrt ((N : ℝ) - n N)) atTop (𝓝 1) := by
    have hc : ContinuousAt (fun x : ℝ => 1 / Real.sqrt (1 - x)) 0 := by
      refine ContinuousAt.div continuousAt_const ?_ (by simp)
      exact (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).continuousAt
    have := hc.tendsto.comp hratio
    simp only [sub_zero, Real.sqrt_one, div_one] at this
    refine this.congr' ?_
    filter_upwards [hlt, eventually_ge_atTop 1] with N hN h1
    have hN' : (0 : ℝ) < N := by exact_mod_cast h1
    have hnN : (n N : ℝ) < N := by exact_mod_cast hN
    simp only [Function.comp]
    rw [one_sub_div hN'.ne', Real.sqrt_div' _ hN'.le, one_div_div]
  have hmain := (hHW.sub hn).mul hfac
  simp only [sub_zero, mul_one] at hmain
  refine hmain.congr' ?_
  filter_upwards [hlt, eventually_ge_atTop 1] with N hN h1
  have hN' : (0 : ℝ) < N := by exact_mod_cast h1
  have hnN : (n N : ℝ) < N := by exact_mod_cast hN
  rw [Nat.cast_sub hN.le]
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN'
  have hs' : 0 < Real.sqrt ((N : ℝ) - n N) := Real.sqrt_pos.mpr (by linarith)
  field_simp
  ring

