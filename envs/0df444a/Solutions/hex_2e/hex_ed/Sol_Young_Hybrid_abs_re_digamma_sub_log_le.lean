-- Prove2me | solution 1 for Young.Hybrid.abs_re_digamma_sub_log_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:54:52.35128+00:00
-- url     : https://prove2.me/submissions/3e94b80f-83d7-4175-b846-a971d5ec5060

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Theorems.hex_4a.hex_bd.Thm_Young_Hybrid_norm_digamma_sub_log_le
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



















/-! ### `Re ψ(x + ib) = log(1 + |b|) + O(1)` on a strip -/



/-! ### The ratio `|Γ(a + ib)/Γ(a' + ib)| ≍ (1 + |b|)^{a - a'}` -/



end Young.Hybrid



open Filter Topology MeasureTheory Set
open Young
open Young.Hybrid

theorem solution {δ A : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {x b : ℝ}
    (hx : δ ≤ x) (hxA : x ≤ A) :
    |(Complex.digamma (x + b * Complex.I)).re - Real.log (1 + |b|)| ≤
      1 / (2 * δ) + (1 / δ ^ 3 + 1 / δ ^ 2) / 3 + Real.log (A + 1) + Real.log (2 / δ) := by
  set z : ℂ := x + b * Complex.I with hz
  have hzre : z.re = x := by simp [hz]
  have hzim : z.im = b := by simp [hz]
  have hzpos : 0 < z.re := by rw [hzre]; linarith
  have hz0 : z ≠ 0 := fun h ↦ by rw [h] at hzpos; simp at hzpos
  have hnz : δ ≤ ‖z‖ := (hzre ▸ hx).trans (Complex.re_le_norm z)
  have hnz' : |b| ≤ ‖z‖ := hzim ▸ Complex.abs_im_le_norm z
  have hnzA : ‖z‖ ≤ A + |b| := by
    calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
      _ = x + |b| := by rw [hzre, hzim, abs_of_pos (by linarith)]
      _ ≤ A + |b| := by linarith
  have hE := norm_digamma_sub_log_le hzpos
  -- `|Re ψ - log |z|| ≤ 1/(2δ) + (δ⁻³ + δ⁻²)/3`
  have h1 : |(Complex.digamma z).re - Real.log ‖z‖| ≤
      1 / (2 * δ) + (1 / δ ^ 3 + 1 / δ ^ 2) / 3 := by
    have hre : (Complex.digamma z).re - Real.log ‖z‖ =
        (Complex.digamma z - Complex.log z + 1 / (2 * z)).re - (1 / (2 * z)).re := by
      simp [Complex.log_re]
    rw [hre]
    have hzp : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have e1 : |(Complex.digamma z - Complex.log z + 1 / (2 * z)).re| ≤
        (1 / δ ^ 3 + 1 / δ ^ 2) / 3 := by
      refine (Complex.abs_re_le_norm _).trans (hE.trans ?_)
      gcongr
    have e2 : |(1 / (2 * z)).re| ≤ 1 / (2 * δ) := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_div, norm_one, norm_mul, Complex.norm_two]
      gcongr
    have := abs_sub (Complex.digamma z - Complex.log z + 1 / (2 * z)).re (1 / (2 * z)).re
    linarith
  -- `|log |z| - log(1 + |b|)| ≤ log(A + 1) + log(2/δ)`
  have h2 : |Real.log ‖z‖ - Real.log (1 + |b|)| ≤ Real.log (A + 1) + Real.log (2 / δ) := by
    have hA1 : 1 ≤ A + 1 := by linarith
    have hb1 : 0 < 1 + |b| := by positivity
    have hzpos' : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hup : ‖z‖ ≤ (A + 1) * (1 + |b|) := by nlinarith [abs_nonneg b]
    have hlo : (δ / 2) * (1 + |b|) ≤ ‖z‖ := by nlinarith [abs_nonneg b]
    have hla : 0 ≤ Real.log (A + 1) := Real.log_nonneg hA1
    have hld : 0 ≤ Real.log (2 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
    rw [abs_le]
    constructor
    · have := Real.log_le_log (by positivity) hlo
      rw [Real.log_mul (by positivity) hb1.ne', Real.log_div hδ.ne' (by norm_num : (2:ℝ) ≠ 0)
        ] at this
      rw [Real.log_div (by norm_num) hδ.ne'] at hld ⊢
      linarith
    · have := Real.log_le_log hzpos' hup
      rw [Real.log_mul (by positivity) hb1.ne'] at this
      linarith
  have := abs_sub_le (Complex.digamma z).re (Real.log ‖z‖) (Real.log (1 + |b|))
  linarith
