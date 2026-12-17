-- Prove2me | solution 1 for Young.Hybrid.tendsto_digamma
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:43:02.96187+00:00
-- url     : https://prove2.me/submissions/98462ee5-7bd7-4be8-8a5f-7b273ba74d48

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Theorems.hex_a6.hex_b7.Thm_Young_Hybrid_tendstoLocallyUniformlyOn_GammaSeq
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





























theorem differentiableOn_GammaSeq {n : ℕ} (hn : n ≠ 0) :
    DifferentiableOn ℂ (fun s ↦ Complex.GammaSeq s n) {s : ℂ | 0 < s.re} := by
  intro s hs
  have hs' : 0 < s.re := hs
  unfold Complex.GammaSeq
  refine DifferentiableAt.differentiableWithinAt ?_
  refine DifferentiableAt.div ?_ ?_ ?_
  · refine DifferentiableAt.mul_const ?_ _
    exact (differentiableAt_id.const_cpow (Or.inl (Nat.cast_ne_zero.mpr hn)))
  · exact DifferentiableAt.fun_finsetProd fun j _ ↦ differentiableAt_id.add_const _
  · rw [Finset.prod_ne_zero_iff]
    intro j _ h
    have := congrArg Complex.re h
    simp at this
    linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]

theorem logDeriv_GammaSeq {n : ℕ} (hn : n ≠ 0) {s : ℂ} (hs : 0 < s.re) :
    logDeriv (fun s ↦ Complex.GammaSeq s n) s =
      Complex.log n - ∑ j ∈ Finset.range (n + 1), 1 / (s + j) := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hj : ∀ j ∈ Finset.range (n + 1), s + (j : ℂ) ≠ 0 := by
    intro j _ h
    have := congrArg Complex.re h
    simp at this
    linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hP : ∏ j ∈ Finset.range (n + 1), (s + (j : ℂ)) ≠ 0 := Finset.prod_ne_zero_iff.mpr hj
  have e : (fun s : ℂ ↦ Complex.GammaSeq s n) =
      fun s : ℂ ↦ ((n : ℂ) ^ s * (Nat.factorial n : ℂ)) / ∏ j ∈ Finset.range (n + 1), (s + (j : ℂ)) := by
    ext s
    simp [Complex.GammaSeq]
  have hdiv := logDeriv_div (f := fun s : ℂ ↦ (n : ℂ) ^ s * (Nat.factorial n : ℂ))
    (g := fun s : ℂ ↦ ∏ j ∈ Finset.range (n + 1), (s + (j : ℂ))) s
    (by simp [hn', Nat.factorial_ne_zero]) hP
    ((differentiableAt_id.const_cpow (Or.inl hn')).mul_const _)
    (DifferentiableAt.fun_finsetProd fun j _ ↦ differentiableAt_id.add_const _)
  beta_reduce at hdiv
  rw [e, hdiv]
  rw [logDeriv_mul_const _ _ (by exact_mod_cast n.factorial_ne_zero),
    logDeriv_prod (f := fun (j : ℕ) (s : ℂ) ↦ s + (j : ℂ))]
  · congr 1
    · rw [logDeriv_apply]
      have hd := ((hasDerivAt_id s).const_cpow (c := (n : ℂ)) (Or.inl hn')).deriv
      simp only [id, mul_one] at hd
      rw [show (HPow.hPow (n : ℂ) : ℂ → ℂ) = fun x ↦ (n : ℂ) ^ x from rfl, hd]
      field_simp [Complex.cpow_ne_zero_iff, hn']
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [logDeriv_apply, deriv_add_const, deriv_id'']
  · exact fun j hj' ↦ hj j hj'
  · exact fun j _ ↦ differentiableAt_id.add_const _




/-! ### The asymptotics `ψ(z) = log z - 1/(2z) + O(|z|⁻²)` -/






















/-! ### Regularity of `Γ` and `ψ` on `Re s > 0` -/



















/-! ### `Re ψ(x + ib) = log(1 + |b|) + O(1)` on a strip -/



/-! ### The ratio `|Γ(a + ib)/Γ(a' + ib)| ≍ (1 + |b|)^{a - a'}` -/



end Young.Hybrid



open Filter Topology MeasureTheory Set
open Young
open Young.Hybrid

/-- **Gauss's limit** for the digamma function: `log n - ∑_{j ≤ n} 1/(s + j) → ψ(s)`. -/
theorem solution {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun n : ℕ ↦ Complex.log n - ∑ j ∈ Finset.range (n + 1), 1 / (s + j)) atTop
      (𝓝 (Complex.digamma s)) := by
  have hU : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hD := (tendstoLocallyUniformlyOn_GammaSeq.deriv
    (eventually_ne_atTop 0 |>.mono fun n hn ↦ differentiableOn_GammaSeq hn) hU).tendsto_at hs
  have hG := Complex.GammaSeq_tendsto_Gamma s
  have hG0 : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs
  have := hD.div hG hG0
  rw [Complex.digamma_def, logDeriv_apply]
  refine this.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  rw [← logDeriv_GammaSeq hn hs, logDeriv_apply]
  rfl
