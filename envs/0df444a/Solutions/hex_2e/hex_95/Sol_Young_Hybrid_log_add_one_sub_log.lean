-- Prove2me | solution 1 for Young.Hybrid.log_add_one_sub_log
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:35:49.023463+00:00
-- url     : https://prove2.me/submissions/67709528-18af-4caf-acb4-6d93ee5405b4

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Mathlib

/-!
# Gauss's limit for the digamma function (Theorem 1.5, stage A1)

Mathlib has Euler's limit `GammaSeq s n → Γ(s)` pointwise. On a vertical strip `a ≤ Re s ≤ b`
with `a > 0` the convergence is uniform, because the error is bounded by the real integral
`∫ |1_{x ≤ n}(1 - x/n)^n - e^{-x}| (x^{a-1} + x^{b-1}) dx` (`norm_GammaSeq_sub_Gamma_le`).
So the derivatives converge too (Weierstrass), and taking logarithmic derivatives gives

* `tendsto_digamma`: `log n - ∑_{j ≤ n} 1/(s + j) → ψ(s)` for `Re s > 0`.
-/

open Filter Topology MeasureTheory Set

namespace Young.Hybrid




































/-! ### The asymptotics `ψ(z) = log z - 1/(2z) + O(|z|⁻²)` -/



theorem add_ofReal_ne_zero {w : ℂ} (hw : 0 < w.re) {t : ℝ} (ht : 0 ≤ t) : w + t ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this
  linarith


















/-! ### Regularity of `Γ` and `ψ` on `Re s > 0` -/



















/-! ### `Re ψ(x + ib) = log(1 + |b|) + O(1)` on a strip -/



/-! ### The ratio `|Γ(a + ib)/Γ(a' + ib)| ≍ (1 + |b|)^{a - a'}` -/



end Young.Hybrid



open Filter Topology MeasureTheory Set
open Young
open Young.Hybrid

/-- The trapezoid rule for `1/(w + t)` on `[0, 1]`, with its exact error term. -/
theorem solution {w : ℂ} (hw : 0 < w.re) :
    Complex.log (w + 1) - Complex.log w =
      (1 / w + 1 / (w + 1)) / 2 -
        ∫ t in (0 : ℝ)..1, ((t : ℂ) * (1 - t)) / (w * (w + 1) * (w + t)) := by
  have hw0 : w ≠ 0 := by simpa using add_ofReal_ne_zero hw le_rfl
  have hw1 : w + 1 ≠ 0 := by simpa using add_ofReal_ne_zero hw zero_le_one
  have hslit : ∀ t : ℝ, 0 ≤ t → w + t ∈ Complex.slitPlane := fun t ht ↦
    Complex.mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))
  have hcont : ∀ g : ℂ → ℂ, ContinuousOn (fun t : ℝ ↦ g (w + t)) (Set.uIcc 0 1) →
      IntervalIntegrable (fun t : ℝ ↦ g (w + t)) volume 0 1 := fun g hg ↦ hg.intervalIntegrable
  have hc1 : ContinuousOn (fun t : ℝ ↦ 1 / (w + t)) (Set.uIcc 0 1) := by
    refine ContinuousOn.div continuousOn_const (by fun_prop) fun t ht ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact add_ofReal_ne_zero hw ht.1
  have hc2 : ContinuousOn (fun t : ℝ ↦ ((t : ℂ) * (1 - t)) / (w * (w + 1) * (w + t)))
      (Set.uIcc 0 1) := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact mul_ne_zero (mul_ne_zero hw0 hw1) (add_ofReal_ne_zero hw ht.1)
  have hFTC : ∫ t in (0 : ℝ)..1, 1 / (w + t) = Complex.log (w + 1) - Complex.log w := by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ Complex.log (w + t))
      (f' := fun t : ℝ ↦ 1 / (w + t)) (a := 0) (b := 1) (fun x hx ↦ ?_) hc1.intervalIntegrable
    · simpa using this
    · rw [Set.uIcc_of_le zero_le_one] at hx
      have h := ((Complex.hasDerivAt_log (hslit x hx.1)).comp (x : ℂ)
        ((hasDerivAt_id (x : ℂ)).const_add w)).comp_ofReal
      simpa [one_div] using h
  have hpt : ∀ t : ℝ, 0 ≤ t → 1 / (w + t) =
      1 / w + (t : ℂ) * (1 / (w + 1) - 1 / w) - ((t : ℂ) * (1 - t)) / (w * (w + 1) * (w + t)) := by
    intro t ht
    have := add_ofReal_ne_zero hw ht
    field_simp
    ring
  have hL : ∫ t in (0 : ℝ)..1, (1 / w + (t : ℂ) * (1 / (w + 1) - 1 / w)) =
      (1 / w + 1 / (w + 1)) / 2 := by
    rw [intervalIntegral.integral_add intervalIntegrable_const
      ((Complex.continuous_ofReal.intervalIntegrable 0 1).mul_const _),
      intervalIntegral.integral_const, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_ofReal, integral_id]
    simp
    ring
  rw [← hFTC, ← hL, ← intervalIntegral.integral_sub
    (intervalIntegrable_const.add ((Complex.continuous_ofReal.intervalIntegrable 0 1).mul_const _))
    hc2.intervalIntegrable]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at ht
  exact hpt t ht.1
