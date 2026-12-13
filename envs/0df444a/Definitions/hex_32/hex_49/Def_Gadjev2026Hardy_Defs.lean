-- Prove2me | Definitions.hex_32.hex_49.Def_Gadjev2026Hardy_Defs
-- name    : Gadjev2026Hardy_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T15:00:37.881779+00:00
-- url     : https://prove2.me/theorems/32498529-0221-518b-b3f1-d3cebf2d60e7
-- title:
--   Finite Hardy inequality: q = p/(p-1), Hardy sums, admissible constants, best constant d_n(p), f*, a*_k, the root alpha, b_0
-- statement:
--   conjExp p = q = p/(p-1). hardyLHS p n a = sum_{k=1}^n ((1/k) sum_{j=1}^k a_j)^p; powSum p n a = sum_{k=1}^n a_k^p. IsHardyConst p n d: the finite Hardy inequality hardyLHS <= d * powSum holds for every nonnegative sequence a. dConst p n = d_n(p), the infimum of the admissible constants (the best constant). fStar p alpha x = x^(-1/p) (alpha q cos(alpha ln x) + sin(alpha ln x)); aStar p alpha k = integral of f* over [k, k+1]. IsAlphaRoot p b alpha: alpha lies in (pi/(2 ln b), pi/ln b) and tan(alpha ln b) + alpha q = 0. bZero p eps = exp(pi / sqrt(min(q/((p-q)(pq+1)^2), 4/(pq)^2) * eps)), the threshold b_0 of Lemma 2.2.
-- source:
--   I. Gadjev, Two-Sided Estimates for the Best Constant in the Finite Hardy Inequality in l_p, arXiv:2612.13332 (2026), Sections 1 to 3

import Mathlib

/-!
# Definitions for Gadjev (2026), the best constant in the finite Hardy inequality in `ℓ_p`

I. Gadjev, *Two-Sided Estimates for the Best Constant in the Finite Hardy Inequality in `ℓ_p`*,
arXiv:2612.13332 (2026).

Sequences are functions `a : ℕ → ℝ`; only `a 1, …, a n` enter the finite inequality.
-/

open Finset Real

namespace Gadjev2026Hardy

/-- The conjugate exponent `q = p/(p-1)`, so that `1/p + 1/q = 1`. -/
noncomputable def conjExp (p : ℝ) : ℝ := p / (p - 1)

/-- Left-hand side of the finite Hardy inequality: `∑_{k=1}^n ((1/k) ∑_{j=1}^k a_j)^p`. -/
noncomputable def hardyLHS (p : ℝ) (n : ℕ) (a : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Icc 1 n, ((1 / (k : ℝ)) * ∑ j ∈ Icc 1 k, a j) ^ p

/-- Right-hand side sum `∑_{k=1}^n a_k^p`. -/
noncomputable def powSum (p : ℝ) (n : ℕ) (a : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Icc 1 n, (a k) ^ p

/-- `d` is an admissible constant in the finite Hardy inequality of length `n`:
`hardyLHS ≤ d · powSum` for every nonnegative sequence. -/
def IsHardyConst (p : ℝ) (n : ℕ) (d : ℝ) : Prop :=
  ∀ a : ℕ → ℝ, (∀ k, 0 ≤ a k) → hardyLHS p n a ≤ d * powSum p n a

/-- The best (smallest) constant `d_n(p)` in the finite Hardy inequality. -/
noncomputable def dConst (p : ℝ) (n : ℕ) : ℝ :=
  sInf {d : ℝ | IsHardyConst p n d}

/-- The near-extremal function `f*(x) = x^{-1/p} (α q cos(α ln x) + sin(α ln x))`. -/
noncomputable def fStar (p α x : ℝ) : ℝ :=
  x ^ (-(1 / p)) * (α * conjExp p * Real.cos (α * Real.log x) + Real.sin (α * Real.log x))

/-- The explicit almost extremal sequence `a*_k = ∫_k^{k+1} f*(x) dx`. -/
noncomputable def aStar (p α : ℝ) (k : ℕ) : ℝ :=
  ∫ x in (k : ℝ)..((k : ℝ) + 1), fStar p α x

/-- `α` is the root of `tan(α ln b) + α q = 0` in `(π/(2 ln b), π/ln b)`. -/
def IsAlphaRoot (p b α : ℝ) : Prop :=
  π / (2 * Real.log b) < α ∧ α < π / Real.log b ∧
    Real.tan (α * Real.log b) + α * conjExp p = 0

/-- The threshold `b_0 = exp(π / √(min{q/((p-q)(pq+1)^2), 4/(pq)^2} ε))` of Lemma 2.2. -/
noncomputable def bZero (p ε : ℝ) : ℝ :=
  Real.exp (π / Real.sqrt (min (conjExp p / ((p - conjExp p) * (p * conjExp p + 1) ^ 2))
    (4 / (p * conjExp p) ^ 2) * ε))

end Gadjev2026Hardy


