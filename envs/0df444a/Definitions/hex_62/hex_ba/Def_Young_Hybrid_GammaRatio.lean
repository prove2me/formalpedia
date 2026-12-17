-- Prove2me | Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
-- name    : Young_Hybrid_GammaRatio
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T15:44:39.60041+00:00
-- url     : https://prove2.me/theorems/62baea3e-05fe-5cd5-a375-cf94a69c717b
-- title:
--   Young hybrid large sieve: GammaRatio definitions
-- statement:
--   Definitions for module `GammaRatio` of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358.
--
--   This bundle declares:
--
--   - `Young.Hybrid.gsKer`: The kernel $1_{0 < x \le  n} (1 - x/n)^n$ of $GammaSeq$.
--   - `Young.Hybrid.gsDom`: The dominating function on a strip.
--   - `Young.Hybrid.gsErr`: The real error integral.
--   - `Young.Hybrid.trapErr`: The trapezoid error $e(w) = log(w+1) - log w - (1/w + 1/(w+1))/2$.
--   - `Young.Hybrid.rhp`: The right half-plane.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/GammaRatio.lean

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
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

/-- The kernel `1_{0 < x ≤ n} (1 - x/n)^n` of `GammaSeq`. -/
noncomputable def gsKer (n : ℕ) (x : ℝ) : ℝ :=
  indicator (Ioc 0 (n : ℝ)) (fun x : ℝ ↦ (1 - x / n) ^ n) x













/-- The dominating function on a strip. -/
noncomputable def gsDom (a b : ℝ) (x : ℝ) : ℝ := Real.exp (-x) * (x ^ (a - 1) + x ^ (b - 1))



/-- The real error integral. -/
noncomputable def gsErr (a b : ℝ) (n : ℕ) : ℝ :=
  ∫ x in Ioi (0 : ℝ), |gsKer n x - Real.exp (-x)| * (x ^ (a - 1) + x ^ (b - 1))
















/-! ### The asymptotics `ψ(z) = log z - 1/(2z) + O(|z|⁻²)` -/









/-- The trapezoid error `e(w) = log(w+1) - log w - (1/w + 1/(w+1))/2`. -/
noncomputable def trapErr (w : ℂ) : ℂ :=
  Complex.log (w + 1) - Complex.log w - (1 / w + 1 / (w + 1)) / 2












/-! ### Regularity of `Γ` and `ψ` on `Re s > 0` -/

/-- The right half-plane. -/
def rhp : Set ℂ := {s : ℂ | 0 < s.re}

















/-! ### `Re ψ(x + ib) = log(1 + |b|) + O(1)` on a strip -/



/-! ### The ratio `|Γ(a + ib)/Γ(a' + ib)| ≍ (1 + |b|)^{a - a'}` -/



end Young.Hybrid


