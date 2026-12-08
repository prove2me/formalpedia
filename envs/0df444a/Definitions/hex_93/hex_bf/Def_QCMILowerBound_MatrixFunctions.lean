-- Prove2me | Definitions.hex_93.hex_bf.Def_QCMILowerBound_MatrixFunctions
-- name    : QCMILowerBound_MatrixFunctions
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:27:03.582992+00:00
-- url     : https://prove2.me/theorems/93bf5a11-206b-5417-ae9d-bee26ac2218b
-- title:
--   Matrix $\sqrt{X}$, $\log X$, $\exp X$, $X^{-1/2}$ by functional calculus, and von Neumann entropy in nats
-- statement:
--   Operators on a finite-dimensional complex Hilbert space are complex matrices over a finite index type. Matrix functions of a Hermitian matrix $X=\sum_i\lambda_i|v_i\rangle\langle v_i|$ are taken by functional calculus, $f(X)=\sum_i f(\lambda_i)|v_i\rangle\langle v_i|$:
--
--   - $\sqrt X$ (`msqrt`), $\log X$ (`mlog`, natural logarithm), $\exp X$ (`mexp`), $X^{-1/2}$ (`minvsqrt`);
--   - the **von Neumann entropy** (p. 1) $S(\rho)=-\operatorname{Tr}\rho\log\rho=\sum_i(-\lambda_i\log\lambda_i)$ in nats, with $0\log 0=0$.
--
--   **Formalization Note** Every statement of the mission applies $\log$ and $X^{-1/2}$ only to positive definite matrices and $\exp$ only to Hermitian ones, so the functional-calculus values off these domains (e.g. $\log 0=0$) never enter a printed formula.
-- source:
--   L. Zhang, J. Wu, A lower bound of quantum conditional mutual information, arXiv:1403.1424v2, Section 1 (p. 1); Sections 2-3 (pp. 4-9)

import Mathlib

open scoped Matrix ComplexOrder

noncomputable section

namespace QCMILowerBound

/-!
# Matrix square root, logarithm, exponential, inverse square root and von Neumann entropy (nats)

L. Zhang, J. Wu, *A lower bound of quantum conditional mutual information*, arXiv:1403.1424v2,
Section 1 (p. 1) and Sections 2-3 (pp. 4-9).

Operators on a finite-dimensional complex Hilbert space are complex matrices indexed by a finite
type. Matrix functions are taken by Mathlib's continuous functional calculus `cfc`: for a
Hermitian `X = Σ λ |v⟩⟨v|`, `f(X) = Σ f(λ) |v⟩⟨v|`. Every statement of the mission applies `mlog`
only to positive definite matrices and `mexp` only to Hermitian ones.
-/

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `√X`, by functional calculus (for positive semidefinite `X`, its positive semidefinite square
root). -/
def msqrt (X : Matrix n n ℂ) : Matrix n n ℂ := cfc Real.sqrt X

/-- The natural matrix logarithm `log X`, by functional calculus. Used only on positive definite
matrices, where it is the usual logarithm. -/
def mlog (X : Matrix n n ℂ) : Matrix n n ℂ := cfc Real.log X

/-- The matrix exponential `exp X` of a Hermitian matrix, by functional calculus. -/
def mexp (X : Matrix n n ℂ) : Matrix n n ℂ := cfc Real.exp X

/-- The inverse square root `X^{-1/2}` by functional calculus with `x ↦ x ^ (-1/2 : ℝ)`. On a
positive definite matrix it is the inverse of `√X`; the mission uses it only there. -/
def minvsqrt (X : Matrix n n ℂ) : Matrix n n ℂ := cfc (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) X

/-- The von Neumann entropy `S(ρ) = −Tr(ρ log ρ)` in nats (natural logarithm), with `0 log 0 = 0`
(p. 1): the trace of `cfc (x ↦ −x log x) ρ`, real part. -/
def entropy (ρ : Matrix n n ℂ) : ℝ := (cfc Real.negMulLog ρ).trace.re

end QCMILowerBound


