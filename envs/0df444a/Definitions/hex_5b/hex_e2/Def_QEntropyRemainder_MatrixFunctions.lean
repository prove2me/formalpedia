-- Prove2me | Definitions.hex_5b.hex_e2.Def_QEntropyRemainder_MatrixFunctions
-- name    : QEntropyRemainder_MatrixFunctions
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:26:24.986305+00:00
-- url     : https://prove2.me/theorems/5be2ffe5-66e8-5a9c-9f11-43c4860d2a2b
-- title:
--   Matrix $\sqrt{\cdot}$, $\ln$, $\exp$; von Neumann entropy $S$, relative entropy $D$, support inclusion and trace norm
-- statement:
--   For a complex square matrix $A$ over a finite index type, $\sqrt A$, $\ln A$ and $\exp A$ are defined by the continuous functional calculus: for Hermitian $A=\sum_i\lambda_i|v_i\rangle\langle v_i|$, $f(A)=\sum_if(\lambda_i)|v_i\rangle\langle v_i|$ (natural logarithm, with $\ln 0:=0$).
--
--   - **von Neumann entropy** (p. 1): $S(\rho)=-\operatorname{Tr}\rho\ln\rho=-\sum_i\lambda_i\ln\lambda_i$, with $0\ln0=0$.
--   - **Relative entropy** (p. 3): $D(\rho\|\sigma)=\operatorname{Tr}\big(\rho[\ln\rho-\ln\sigma]\big)$ (real part of the trace).
--   - **Support inclusion**: $\operatorname{supp}\rho\subseteq\operatorname{supp}\sigma$, i.e. $\ker\sigma\subseteq\ker\rho$.
--   - **Trace norm** (p. 3): $\operatorname{Tr}|X|=\operatorname{Tr}\sqrt{X^\dagger X}$, the sum of the singular values of $X$.
--
--   **Formalization Note** $D$ is real-valued. When $\operatorname{supp}\rho\subseteq\operatorname{supp}\sigma$ it is the usual (finite) relative entropy, because $\ln\sigma$ is only evaluated on the support of $\sigma$; otherwise the usual value is $+\infty$ and the formula is not meaningful, so every statement of the mission that uses $D$ either assumes the support inclusion (or $\sigma$ positive definite) or is in a case where it holds automatically.
-- source:
--   E. A. Carlen, E. H. Lieb, Remainder Terms for Some Quantum Entropy Inequalities, arXiv:1402.3840v2, Section 1 (p. 1) and Section 2.1 (p. 3)

import Mathlib

open scoped Matrix ComplexOrder

noncomputable section

namespace QEntropyRemainder

/-!
# Matrix functions, von Neumann entropy, relative entropy, trace norm

Carlen and Lieb, *Remainder Terms for Some Quantum Entropy Inequalities*, arXiv:1402.3840v2,
Section 1 (p. 1) and Section 2.1 (p. 3).

All objects live on finite-dimensional spaces: an operator is a complex matrix indexed by a finite
type `n`. Square root, logarithm and exponential are taken by Mathlib's continuous functional
calculus (`cfc`), i.e. by applying the real function to the eigenvalues of a Hermitian matrix.
The logarithm is the natural logarithm; `Real.log 0 = 0`, so `ρ * mlog ρ` has eigenvalues
`λ ln λ` with the convention `0 ln 0 = 0`.
-/

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `√A = A^{1/2}`, by functional calculus (for a positive semidefinite `A`, its positive
semidefinite square root). -/
def msqrt (A : Matrix n n ℂ) : Matrix n n ℂ := cfc Real.sqrt A

/-- `ln A`, the natural logarithm by functional calculus (for a positive definite `A`, the usual
matrix logarithm; on the kernel of a positive semidefinite `A` it takes the value `0`). -/
def mlog (A : Matrix n n ℂ) : Matrix n n ℂ := cfc Real.log A

/-- `exp A` of a Hermitian matrix `A`, by functional calculus. -/
def mexp (A : Matrix n n ℂ) : Matrix n n ℂ := cfc Real.exp A

/-- von Neumann entropy in nats, `S(ρ) = −Tr ρ ln ρ` (p. 1), i.e. `−Σ λ ln λ` over the eigenvalues
of `ρ` with `0 ln 0 = 0`. The trace is real for Hermitian `ρ`; its real part is taken. -/
def vnEntropy (ρ : Matrix n n ℂ) : ℝ := -((ρ * mlog ρ).trace.re)

/-- Relative entropy `D(ρ‖σ) = Tr(ρ [ln ρ − ln σ])` (p. 3), real-valued. When
`supp ρ ⊆ supp σ` (`SuppLE ρ σ`) this is the usual (finite) relative entropy; otherwise the usual
value is `+∞` and this expression is not meaningful, so every statement using `relEntropy`
either assumes `SuppLE` (or `σ` positive definite) or is in a situation where it is automatic. -/
def relEntropy (ρ σ : Matrix n n ℂ) : ℝ := (ρ * (mlog ρ - mlog σ)).trace.re

/-- Support inclusion `supp ρ ⊆ supp σ`, stated as `ker σ ⊆ ker ρ`. -/
def SuppLE (ρ σ : Matrix n n ℂ) : Prop := ∀ v : n → ℂ, σ *ᵥ v = 0 → ρ *ᵥ v = 0

/-- Trace norm `Tr|X| = Tr √(X† X)`, the sum of the singular values of `X` (for Hermitian `X`, the
sum of the absolute values of its eigenvalues), p. 3. -/
def traceNorm (X : Matrix n n ℂ) : ℝ := (msqrt (Xᴴ * X)).trace.re

end QEntropyRemainder


