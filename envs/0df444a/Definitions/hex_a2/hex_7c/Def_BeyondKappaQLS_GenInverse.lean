-- Prove2me | Definitions.hex_a2.hex_7c.Def_BeyondKappaQLS_GenInverse
-- name    : BeyondKappaQLS_GenInverse
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:27:31.952974+00:00
-- url     : https://prove2.me/theorems/a27c222e-eb83-5f55-93e2-5cdfe91083f8
-- title:
--   One-sided limits, $y$-quantiles and the generalized inverse $f^+$ (Definition 1)
-- statement:
--   For $f:\mathbb R\to\mathbb R$ write $f(x-)$ and $f(x+)$ for the one-sided limits (Eq. (35)). A point $x$ is a **$y$-quantile** of $f$ if $f(x-)\le y\le f(x+)$.
--
--   **Definition 1** (generalized inverse). For non-decreasing $f$,
--   $$f^+(y)=\sup\{x\in\mathbb R: f(x-)\le y\le f(x+)\},$$
--   the supremum taken in the extended reals $[-\infty,+\infty]$, with $\sup\emptyset=-\infty$.
--
--   **Formalization Note** The one-sided limits are Mathlib's `Function.leftLim` and `Function.rightLim`; for a monotone $f:\mathbb R\to\mathbb R$ they are the genuine strict one-sided limits. $f^+(y)$ is an `EReal` supremum, so $\sup\emptyset=\bot=-\infty$ and an unbounded set gives $+\infty$.
-- source:
--   Dalzell, Li and Su, arXiv:2607.07691v2, Eq. (35) and Definition 1, p. 16

import Mathlib

set_option autoImplicit false

/-!
One-sided limits, quantiles and the generalized inverse `f⁺` of a non-decreasing function
(A. M. Dalzell, J. Li, Y. Su, *Faster quantum linear system solver beyond the condition number*,
arXiv:2607.07691v2, Eq. (35) and Definition 1, p. 16).

The one-sided limits `f(x−)`, `f(x+)` are Mathlib's `Function.leftLim f x`, `Function.rightLim f x`;
for a non-decreasing `f : ℝ → ℝ` both are the genuine strict one-sided limits (every point of `ℝ`
is approached from both sides, and a monotone function has one-sided limits everywhere).
-/

noncomputable section

namespace BeyondKappaQLS

/-- `x` is a `y`-quantile of `f`: `f(x−) ≤ y ≤ f(x+)` (arXiv:2607.07691v2, p. 16, before
Definition 1). -/
def IsQuantile (f : ℝ → ℝ) (y x : ℝ) : Prop :=
  Function.leftLim f x ≤ y ∧ y ≤ Function.rightLim f x

/-- **Definition 1** (generalized inverse, arXiv:2607.07691v2, p. 16). For a non-decreasing
`f : ℝ → ℝ`, `f⁺(y) = sup {x ∈ ℝ : f(x−) ≤ y ≤ f(x+)}`, the supremum taken in the extended reals
`[-∞, +∞]`, with the convention `sup ∅ = -∞` (in `EReal`, `sSup ∅ = ⊥`). -/
def genInv (f : ℝ → ℝ) (y : ℝ) : EReal :=
  sSup ((fun x : ℝ => (x : EReal)) '' {x : ℝ | IsQuantile f y x})

end BeyondKappaQLS


