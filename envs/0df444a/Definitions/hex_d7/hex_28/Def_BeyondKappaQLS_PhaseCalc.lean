-- Prove2me | Definitions.hex_d7.hex_28.Def_BeyondKappaQLS_PhaseCalc
-- name    : BeyondKappaQLS_PhaseCalc
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:27:44.083295+00:00
-- url     : https://prove2.me/theorems/d728b5e4-5515-52dd-a64a-25fb9d644241
-- title:
--   Functions $f(W)$ of the walk operator $W=(2\Pi_0-I)(I-2\Pi_1)$ on a finite-dimensional Hilbert space
-- statement:
--   On a finite-dimensional complex inner product space, for operators $\Pi_0,\Pi_1$: $W=(2\Pi_0-I)(I-2\Pi_1)$, and for a phase function $f$ on the unit circle, $f(W)=\sum_\lambda f(\lambda)P_\lambda$, the sum over the eigenvalues $\lambda$ of the normal operator $W$ with eigenprojections $P_\lambda$.
--
--   **Formalization Note** $f(W)$ is Mathlib's continuous functional calculus `cfc f W` in the C*-algebra of operators. For orthogonal projections $\Pi_0,\Pi_1$, $W$ is unitary, hence normal, and its spectrum is a finite subset of the unit circle. So every $f$ is continuous on the spectrum, `cfc` is the spectral sum above, and values of $f$ off the circle play no role.
-- source:
--   Dalzell, Li and Su, arXiv:2607.07691v2, Lemma 10 (p. 31)

import Mathlib

set_option autoImplicit false

/-!
Functions of the walk operator `W = (2Π₀ − I)(I − 2Π₁)` of two orthogonal projections on a
finite-dimensional complex inner product space (A. M. Dalzell, J. Li, Y. Su, *Faster quantum
linear system solver beyond the condition number*, arXiv:2607.07691v2, Lemma 10, p. 31).

`W` is unitary (a product of two reflections). For a phase function `f` on the unit circle,
`f(W) = Σ_λ f(λ) P_λ` is the functional calculus image of `W` (the sum over the eigenvalues `λ` of
`W` of `f(λ)` times the eigenprojection), here Mathlib's continuous functional calculus `cfc` of
the normal operator `W` (on a finite-dimensional space the spectrum is finite, so every `f` is
continuous on it).
-/

noncomputable section

namespace BeyondKappaQLS

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- The walk operator `W = (2Π₀ − I)(I − 2Π₁)` on `E` (arXiv:2607.07691v2, Lemma 10, p. 31). -/
def walkCLM (P₀ P₁ : E →L[ℂ] E) : E →L[ℂ] E :=
  ((2 : ℂ) • P₀ - 1) * (1 - (2 : ℂ) • P₁)

/-- `f(W)` for a phase function `f` on the unit circle (values off the circle are irrelevant
for unitary `W`): the functional calculus `Σ_λ f(λ) P_λ` of the normal operator `W`. -/
def phaseApply (f : ℂ → ℂ) (W : E →L[ℂ] E) : E →L[ℂ] E :=
  cfc f W

end BeyondKappaQLS


