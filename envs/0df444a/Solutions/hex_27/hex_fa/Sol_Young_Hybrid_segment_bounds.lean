-- Prove2me | solution 1 for Young.Hybrid.segment_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:34:11.437019+00:00
-- url     : https://prove2.me/submissions/79c22348-de9e-4d14-861f-751a802465d7

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_94.hex_be.Def_Young_Hybrid_GammaDeriv
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Mathlib

/-!
# Derivatives of the gamma factor `γ_s(r)` (Theorem 1.5, stage A1)

For `0 < σ₀ ≤ σ ≤ 1/2` and all real `y`, `r` (with `s = σ + iy`):
`|∂_r^j γ_s(r)| ≤ C (1 + |y|)^5 (1 + |r|)^{2σ - 1 - j}` for `j ≤ 2`.

The proof writes `γ' = γ L` with `L = (i/2)(ψ(a₊) - ψ(b₊) - ψ(a₋) + ψ(b₋))`, where
`a₊ = (s + ir)/2`, `b₊ = (1 - s + ir)/2`, `a₋ = (s - ir)/2`, `b₋ = (1 - s - ir)/2`.
Each pair `a, b` differs by `s - 1/2`, and the segment between them stays at distance
`≥ (σ₀/4)(1 + |r|)/(1 + |y|)` from `0`; so the mean value theorem with `|ψ'(z)| ≪ 1/|z|`
bounds `L`, and `ψ'(z) = 1/z + O(|z|^{-2})` bounds `L'`.
-/

open Filter Topology Set Metric

namespace Young.Hybrid















/-! ### Distance from `0` along the segments -/







theorem mem_segment_re_im {a b z : ℂ} (hz : z ∈ segment ℝ a b) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ z.re = (1 - t) * a.re + t * b.re ∧
      z.im = (1 - t) * a.im + t * b.im := by
  rw [segment_eq_image] at hz
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hz
  exact ⟨t, ht0, ht1, by simp, by simp⟩



/-! ### Derivatives -/























/-! ### Bounds for `L` and `L'` -/









/-! ### The derivative bounds -/





end Young.Hybrid



open Filter Topology Set Metric
open Young
open Young.Hybrid

/-- Along a segment whose endpoints have real parts in `[c, ∞)` and imaginary parts `u ± v`,
the real part stays `≥ c` and the imaginary part stays `≥ |u| - |v|` in size. -/
theorem solution {a b : ℂ} {c u v : ℝ} (ha : c ≤ a.re) (hb : c ≤ b.re)
    (hai : a.im = u + v) (hbi : b.im = u - v) {z : ℂ} (hz : z ∈ segment ℝ a b) :
    c ≤ z.re ∧ |u| - |v| ≤ |z.im| := by
  obtain ⟨t, ht0, ht1, hre, him⟩ := mem_segment_re_im hz
  refine ⟨by rw [hre]; nlinarith, ?_⟩
  rw [him, hai, hbi]
  have e : (1 - t) * (u + v) + t * (u - v) = u + (1 - 2 * t) * v := by ring
  rw [e]
  have h1 : |(1 - 2 * t) * v| ≤ |v| := by
    rw [abs_mul]
    have : |1 - 2 * t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    nlinarith [abs_nonneg v, abs_nonneg (1 - 2 * t)]
  have := abs_sub_abs_le_abs_sub u (-((1 - 2 * t) * v))
  rw [abs_neg, sub_neg_eq_add] at this
  linarith
