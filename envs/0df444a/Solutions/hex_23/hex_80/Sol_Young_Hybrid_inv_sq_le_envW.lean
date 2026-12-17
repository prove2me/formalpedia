-- Prove2me | solution 1 for Young.Hybrid.inv_sq_le_envW
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:22.167228+00:00
-- url     : https://prove2.me/submissions/eac53fa6-5eff-4339-a4fd-50945825aec9

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_77.hex_1b.Def_Young_Hybrid_Averaging
import Mathlib

/-!
# Averaging a block-bounded function against a decaying envelope (blueprint, Prop. 5.5 Step 8)

If `G ≥ 0` is continuous and `∫_a^{a+s} G ≤ D` for every `a`, then
`∫ G(t) (1 + |t|/s)^{-2} dt ≤ 4D` (`integral_env_le`). In `S_∞` this is what turns the separation
frequency `τ` into the gain `T/U`: the `τ`-average of `w(|t − τ|/T)` is `≪ (T/U)(1 + |t|/U)^{-2}`.
-/

open Finset MeasureTheory Filter Topology

namespace Young.Hybrid























end Young.Hybrid



open Finset MeasureTheory Filter Topology
open Young
open Young.Hybrid

/-- On `|t − cη| < 2T`, `(1 + |η|)^{-2} ≤ 4 (1 + |t|/s)^{-2}` when `4T ≤ s` and `c ≤ s`. -/
theorem solution {T c s : ℝ} (hc : 0 < c) (hs4 : 4 * T ≤ s) (hsc : c ≤ s) {t η : ℝ}
    (h : |t - c * η| < 2 * T) : ((1 + |η|) ^ 2)⁻¹ ≤ 4 * envW s t := by
  have hs : 0 < s := hc.trans_le hsc
  unfold envW
  have ht : |t| ≤ c * |η| + 2 * T := by
    have := abs_sub_abs_le_abs_sub t (c * η)
    rw [abs_mul, abs_of_pos hc] at this
    linarith
  have h1 : |t| / s ≤ |η| + 1 / 2 := by
    rw [div_le_iff₀ hs]
    have : c * |η| ≤ s * |η| := mul_le_mul_of_nonneg_right hsc (abs_nonneg η)
    nlinarith
  have h2 : 0 < 1 + |t| / s := by positivity
  have h3 : 1 + |t| / s ≤ 2 * (1 + |η|) := by linarith [abs_nonneg η]
  rw [show (4 : ℝ) * ((1 + |t| / s) ^ 2)⁻¹ = ((1 + |t| / s) ^ 2 / 4)⁻¹ by field_simp]
  apply inv_anti₀ (by positivity)
  nlinarith
