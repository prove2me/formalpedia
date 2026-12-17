-- Prove2me | solution 1 for Young.Hybrid.integral_inv_line
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:22:53.724055+00:00
-- url     : https://prove2.me/submissions/1bc61a11-3419-4422-b6a1-1b0101876993

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Mathlib

/-!
# Shifting a vertical contour past a simple pole (blueprint, stage 6)

`contour_shift`: let `a < Re s₀ < b`, and let `f = G + c/(s - s₀)` off `s₀`, where `G` is
holomorphic on the closed strip `a ≤ Re s ≤ b`. If `f` is integrable on the lines `Re s = a` and
`Re s = b` and `f(σ + iT) → 0` as `|T| → ∞` uniformly in `σ ∈ [a, b]`, then
`∫ f(b + it) dt - ∫ f(a + it) dt = 2π c`, that is
`(1/2πi) ∫_{(b)} f - (1/2πi) ∫_{(a)} f = c = Res_{s₀} f`.

The proof applies Cauchy's theorem for rectangles (Mathlib) to `G` on `[a, b] × [-T, T]` and lets
`T → ∞`. The polar part is integrated by hand:
`∫_l^r du/(β + iu) = arctan(r/β) - arctan(l/β) - (i/2)(log(β² + r²) - log(β² + l²))`
(`integral_inv_line`), which tends to `π sign β` on `[-T - y₀, T - y₀]` (`tendsto_integral_inv_line`).
-/

open MeasureTheory Set Complex Filter Topology intervalIntegral

namespace Young.Hybrid















end Young.Hybrid



open MeasureTheory Set Complex Filter Topology intervalIntegral

/-- `∫_l^r du/(β + iu) = arctan(r/β) - arctan(l/β) - (i/2)(log(β² + r²) - log(β² + l²))`. -/
theorem solution {β : ℝ} (hβ : β ≠ 0) (l r : ℝ) :
    ∫ u in l..r, 1 / ((β : ℂ) + u * I) =
      ((Real.arctan (r / β) - Real.arctan (l / β) : ℝ) : ℂ) -
        I * (((Real.log (β ^ 2 + r ^ 2) - Real.log (β ^ 2 + l ^ 2)) / 2 : ℝ) : ℂ) := by
  have hpos : ∀ u : ℝ, 0 < β ^ 2 + u ^ 2 := fun u ↦ by positivity
  have hne : ∀ u : ℝ, (β : ℂ) + u * I ≠ 0 := fun u h ↦ by
    have := congrArg Complex.re h
    simp at this
    exact hβ this
  set F : ℝ → ℂ := fun u ↦ ((Real.arctan (u / β) : ℝ) : ℂ) -
    I * (((Real.log (β ^ 2 + u ^ 2)) / 2 : ℝ) : ℂ)
  have hF : ∀ u : ℝ, HasDerivAt F (1 / ((β : ℂ) + u * I)) u := by
    intro u
    have h1 : HasDerivAt (fun u : ℝ ↦ Real.arctan (u / β)) (1 / (1 + (u / β) ^ 2) * (1 / β)) u :=
      ((hasDerivAt_id u).div_const β).arctan.congr_deriv (by simp [div_eq_mul_inv])
    have hq0 : HasDerivAt (fun u : ℝ ↦ β ^ 2 + u ^ 2) (2 * u) u := by
      simpa using (hasDerivAt_pow 2 u).const_add (β ^ 2)
    have h2 : HasDerivAt (fun u : ℝ ↦ Real.log (β ^ 2 + u ^ 2) / 2)
        ((2 * u) / (β ^ 2 + u ^ 2) / 2) u := (hq0.log (hpos u).ne').div_const 2
    have h3 := (h1.ofReal_comp).sub (h2.ofReal_comp.const_mul I)
    refine h3.congr_deriv ?_
    symm
    have hβc : (β : ℂ) ≠ 0 := by exact_mod_cast hβ
    have hq : ((β : ℂ) ^ 2 + (u : ℂ) ^ 2) ≠ 0 := by exact_mod_cast (hpos u).ne'
    have hq' : (1 + ((u : ℂ) / β) ^ 2) ≠ 0 := by
      rw [div_pow, ← mul_div_cancel_left₀ (1 : ℂ) (pow_ne_zero 2 hβc), ← add_div]
      exact div_ne_zero (by rw [mul_one]; exact hq) (pow_ne_zero 2 hβc)
    push_cast
    have key : ((β : ℂ) + u * I) * ((β : ℂ) - u * I) = (β : ℂ) ^ 2 + (u : ℂ) ^ 2 := by
      ring_nf; rw [I_sq]; ring
    calc 1 / ((β : ℂ) + u * I) = ((β : ℂ) - u * I) / ((β : ℂ) ^ 2 + (u : ℂ) ^ 2) := by
          rw [eq_div_iff hq, ← key]; field_simp [hne u]
      _ = _ := by field_simp
  rw [integral_eq_sub_of_hasDerivAt (fun u _ ↦ hF u)]
  · simp only [F]
    push_cast
    ring
  · exact (continuous_const.div (continuous_const.add (continuous_ofReal.mul continuous_const))
      hne).intervalIntegrable l r
