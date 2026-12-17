-- Prove2me | solution 1 for Young.Hybrid.sum_inv_sq_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:36:36.728117+00:00
-- url     : https://prove2.me/submissions/e8e2759e-c4ab-4ef4-be63-8ec7a4876476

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






















/-! ### Regularity of `Γ` and `ψ` on `Re s > 0` -/



















/-! ### `Re ψ(x + ib) = log(1 + |b|) + O(1)` on a strip -/



/-! ### The ratio `|Γ(a + ib)/Γ(a' + ib)| ≍ (1 + |b|)^{a - a'}` -/



end Young.Hybrid



open Filter Topology MeasureTheory Set
open Young
open Young.Hybrid

/-- `∑_{j < n} 1/(R + j)² ≤ 1/R² + 1/R`. -/
theorem solution {R : ℝ} (hR : 0 < R) (n : ℕ) :
    ∑ j ∈ Finset.range n, 1 / (R + j) ^ 2 ≤ 1 / R ^ 2 + 1 / R := by
  have key : ∀ n : ℕ, ∑ j ∈ Finset.range (n + 1), 1 / (R + j) ^ 2 ≤
      1 / R ^ 2 + 1 / R - 1 / (R + n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have h1 : 1 / (R + ((n + 1 : ℕ) : ℝ)) ^ 2 ≤ 1 / (R + n) - 1 / (R + ((n + 1 : ℕ) : ℝ)) := by
        push_cast
        have hp : 0 < R + n := by positivity
        rw [div_sub_div _ _ hp.ne' (by positivity), div_le_div_iff₀ (by positivity)
          (by positivity)]
        nlinarith
      linarith
  rcases n with _ | n
  · simp; positivity
  · have := key n
    have : 0 < 1 / (R + n) := by positivity
    linarith
