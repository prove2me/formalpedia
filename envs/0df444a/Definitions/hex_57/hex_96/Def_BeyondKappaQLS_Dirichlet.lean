-- Prove2me | Definitions.hex_57.hex_96.Def_BeyondKappaQLS_Dirichlet
-- name    : BeyondKappaQLS_Dirichlet
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:27:43.353135+00:00
-- url     : https://prove2.me/theorems/57964677-7729-58a8-b665-289c8abba2fc
-- title:
--   The Dirichlet kernel $D_d$, Laurent polynomials, $g(f)$ and the walk operator $W=(2\Pi_0-I)(I-2\Pi_1)$ on matrices
-- statement:
--   For $d=2m+1$ ($m\ge0$):
--   - **Dirichlet kernel** (Eq. (113)): $D_d(z)=\frac1d\sum_{k=-m}^m z^k$, so $D_d(e^{i\theta})=\frac1d\sum_{k=-m}^me^{ik\theta}$.
--   - **Laurent polynomial**: $f(z)=\sum_{k=-m}^mc_kz^k$.
--   - For a function $f$ on the unit circle: $\max_{\theta\in[-\pi,\pi]}|f(e^{i\theta})|$ and $g(f)=\max_{\theta\in[-\pi,\pi]}|f(e^{i\theta})\sin(\theta/2)|$ (Eq. (111)).
--   - For matrices: $W=(2\Pi_0-I)(I-2\Pi_1)$ and $D_d(W)=\frac1d\sum_{k=-m}^mW^k$ (Eq. (113)).
--
--   **Formalization Note** The two maxima are real suprema over $\theta\in[-\pi,\pi]$ of functions that are bounded wherever they are used. Negative powers $W^{-k}$ use the matrix inverse, which is $W^\dagger$ for the unitary $W$ of the paper.
-- source:
--   Dalzell, Li and Su, arXiv:2607.07691v2, Lemma 10 (p. 31), Eqs. (111), (113) (p. 33), Proposition 12 (p. 34)

import Mathlib

set_option autoImplicit false

/-!
The walk operator `W = (2Π₀ − I)(I − 2Π₁)`, the Dirichlet kernel `D_d` and the filter quantity
`g(f)` (A. M. Dalzell, J. Li, Y. Su, *Faster quantum linear system solver beyond the condition
number*, arXiv:2607.07691v2, Lemma 10, p. 31; Eqs. (111) and (113), p. 33).

Throughout, `d = 2m + 1` is a positive odd integer, parametrized by `m : ℕ`. A function on the unit
circle `{e^{iθ}}` is a function `f : ℂ → ℂ` evaluated at `e^{iθ}`, `θ ∈ [−π, π]`.
-/

noncomputable section

open Matrix

namespace BeyondKappaQLS

/-- The Dirichlet kernel `D_d(z) = (1/d) Σ_{k=−m}^{m} z^k`, `d = 2m + 1`, on the unit circle
(arXiv:2607.07691v2, Eq. (113), p. 33): `D_d(e^{iθ}) = (1/d) Σ_{k=−m}^{m} e^{ikθ}`. -/
def dirichletFn (m : ℕ) (z : ℂ) : ℂ :=
  ((2 * m + 1 : ℂ))⁻¹ * ∑ k ∈ Finset.Icc (-(m : ℤ)) m, z ^ k

/-- The Laurent polynomial `f(z) = Σ_{k=−m}^{m} c_k z^k`, so `f(e^{iθ}) = Σ_k c_k e^{ikθ}`
(arXiv:2607.07691v2, Proposition 12, p. 34). -/
def laurentPoly (m : ℕ) (c : ℤ → ℂ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.Icc (-(m : ℤ)) m, c k * z ^ k

/-- `max_{θ ∈ [−π, π]} |f(e^{iθ})|`, read as a supremum (arXiv:2607.07691v2, Lemma 10, item 1). -/
def circleSup (f : ℂ → ℂ) : ℝ :=
  sSup ((fun θ : ℝ => ‖f (Complex.exp (θ * Complex.I))‖) '' Set.Icc (-Real.pi) Real.pi)

/-- `g(f) = max_{θ ∈ [−π, π]} |f(e^{iθ}) sin(θ/2)|`, read as a supremum (arXiv:2607.07691v2,
Eq. (111), p. 33, and Lemma 10, item 3). -/
def gval (f : ℂ → ℂ) : ℝ :=
  sSup ((fun θ : ℝ => ‖f (Complex.exp (θ * Complex.I))‖ * |Real.sin (θ / 2)|) ''
    Set.Icc (-Real.pi) Real.pi)

variable {h : Type*} [Fintype h] [DecidableEq h]

/-- The walk operator `W = (2Π₀ − I)(I − 2Π₁)` (arXiv:2607.07691v2, Lemma 10, p. 31, and
Proposition 13, p. 34). -/
def walkOp (P₀ P₁ : Matrix h h ℂ) : Matrix h h ℂ :=
  ((2 : ℂ) • P₀ - 1) * (1 - (2 : ℂ) • P₁)

/-- The Dirichlet filter `D_d(W) = (1/d) Σ_{k=−m}^{m} W^k` of a (unitary) matrix `W`, `d = 2m + 1`
(arXiv:2607.07691v2, Eq. (113), p. 33); negative powers are powers of `W⁻¹ = W†`. -/
def dirichletOp (m : ℕ) (W : Matrix h h ℂ) : Matrix h h ℂ :=
  ((2 * m + 1 : ℂ))⁻¹ • ∑ k ∈ Finset.Icc (-(m : ℤ)) m, W ^ k

end BeyondKappaQLS


