-- Prove2me | solution 1 for Young.Hybrid.norm_Gamma_ratio_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:01:40.286135+00:00
-- url     : https://prove2.me/submissions/551be9af-c4fd-408c-b00d-b6398dda767d

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Theorems.hex_80.hex_eb.Thm_Young_Hybrid_Gamma_horiz
import Theorems.hex_2e.hex_ed.Thm_Young_Hybrid_abs_re_digamma_sub_log_le
import Theorems.hex_ab.hex_c1.Thm_Young_Hybrid_differentiableOn_digamma_rhp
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






















/-! ### Regularity of `Γ` and `ψ` on `Re s > 0` -/













theorem continuous_digamma_horiz (b : ℝ) {a₀ : ℝ} (ha₀ : 0 < a₀) :
    ContinuousOn (fun x : ℝ ↦ Complex.digamma (x + b * Complex.I)) (Set.Ici a₀) := by
  refine (differentiableOn_digamma_rhp.continuousOn).comp (by fun_prop) fun x hx ↦ ?_
  show 0 < ((x : ℂ) + b * Complex.I).re
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  simp only [mul_zero, zero_mul, sub_zero, add_zero]
  exact ha₀.trans_le hx



theorem norm_Gamma_horiz (b : ℝ) {a a' : ℝ} (ha' : 0 < a') (haa : a' ≤ a) :
    ‖Complex.Gamma (a + b * Complex.I)‖ = ‖Complex.Gamma (a' + b * Complex.I)‖ *
      Real.exp (∫ x in a'..a, (Complex.digamma (x + b * Complex.I)).re) := by
  rw [Gamma_horiz b ha' haa, norm_mul, Complex.norm_exp]
  congr 2
  have hi : IntervalIntegrable (fun x : ℝ ↦ Complex.digamma (x + b * Complex.I)) volume a' a := by
    refine ((continuous_digamma_horiz b ha').mono ?_).intervalIntegrable
    intro t ht
    rw [Set.uIcc_of_le haa] at ht
    exact ht.1
  exact (intervalIntegral.intervalIntegral_re hi).symm

/-! ### `Re ψ(x + ib) = log(1 + |b|) + O(1)` on a strip -/



/-! ### The ratio `|Γ(a + ib)/Γ(a' + ib)| ≍ (1 + |b|)^{a - a'}` -/



end Young.Hybrid



open Filter Topology MeasureTheory Set
open Young
open Young.Hybrid

/-- Two-sided bound for `log |Γ(a + ib)| - log |Γ(a' + ib)|` on a strip `δ ≤ a' ≤ a ≤ A`. -/
theorem solution {δ A : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {a a' b : ℝ}
    (ha' : δ ≤ a') (haa : a' ≤ a) (haA : a ≤ A) :
    let K := 1 / (2 * δ) + (1 / δ ^ 3 + 1 / δ ^ 2) / 3 + Real.log (A + 1) + Real.log (2 / δ)
    ‖Complex.Gamma (a' + b * Complex.I)‖ * (Real.exp (-(K * (a - a'))) *
        (1 + |b|) ^ (a - a')) ≤ ‖Complex.Gamma (a + b * Complex.I)‖ ∧
      ‖Complex.Gamma (a + b * Complex.I)‖ ≤
        ‖Complex.Gamma (a' + b * Complex.I)‖ * (Real.exp (K * (a - a')) * (1 + |b|) ^ (a - a')) := by
  intro K
  have ha'0 : 0 < a' := hδ.trans_le ha'
  rw [norm_Gamma_horiz b ha'0 haa]
  set I := ∫ x in a'..a, (Complex.digamma (x + b * Complex.I)).re with hI
  have hL : (a - a') * Real.log (1 + |b|) = ∫ x in a'..a, Real.log (1 + |b|) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
  have hi : IntervalIntegrable (fun x : ℝ ↦ (Complex.digamma (x + b * Complex.I)).re) volume a' a := by
    refine ((Complex.continuous_re.comp_continuousOn (continuous_digamma_horiz b ha'0)).mono
      ?_).intervalIntegrable
    intro t ht
    rw [Set.uIcc_of_le haa] at ht
    exact ht.1
  have hdiff : |I - (a - a') * Real.log (1 + |b|)| ≤ K * (a - a') := by
    rw [hL, hI, ← intervalIntegral.integral_sub hi intervalIntegrable_const]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a') (b := a) (C := K)
      (f := fun x ↦ (Complex.digamma (x + b * Complex.I)).re - Real.log (1 + |b|))
      (fun x hx ↦ by
        rw [Set.uIoc_of_le haa] at hx
        rw [Real.norm_eq_abs]
        exact abs_re_digamma_sub_log_le hδ hδ1 (ha'.trans hx.1.le) (hx.2.trans haA))
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ a - a')] at this
    linarith [this]
  have hpow : (1 + |b|) ^ (a - a') = Real.exp ((a - a') * Real.log (1 + |b|)) := by
    rw [Real.rpow_def_of_pos (by positivity), mul_comm]
  rw [abs_le] at hdiff
  have hG0 := norm_nonneg (Complex.Gamma (a' + b * Complex.I))
  constructor
  · refine mul_le_mul_of_nonneg_left ?_ hG0
    rw [hpow, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  · refine mul_le_mul_of_nonneg_left ?_ hG0
    rw [hpow, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
