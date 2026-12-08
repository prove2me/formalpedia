-- Prove2me | Definitions.hex_8a.hex_5b.Def_ZhangCMISelfComm_MatrixFunctions
-- name    : ZhangCMISelfComm_MatrixFunctions
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:26:32.128404+00:00
-- url     : https://prove2.me/theorems/8a5be416-d88d-540f-b06f-de9c3340664c
-- title:
--   Matrix square root, generalized inverse square root $A^{-1/2}$, $\log_2$, support inclusion and relative entropy in bits
-- statement:
--   Operators on a finite-dimensional complex Hilbert space are complex matrices over a finite index type. Matrix functions of a Hermitian matrix $A=\sum_i\lambda_i|v_i\rangle\langle v_i|$ are taken by functional calculus, $f(A)=\sum_i f(\lambda_i)|v_i\rangle\langle v_i|$.
--
--   - $A^{1/2}=\sum_i\sqrt{\lambda_i}\,|v_i\rangle\langle v_i|$.
--   - The **generalized inverse square root** $A^{-1/2}=\sum_{\lambda_i>0}\lambda_i^{-1/2}|v_i\rangle\langle v_i|$: the inverse square root on the support of $A$ and $0$ on its kernel (p. 4, $\rho_B^{-1/2}$; p. 3, $\Phi(\sigma)^{-1/2}$).
--   - $\log_2 A=\sum_i\log_2\lambda_i\,|v_i\rangle\langle v_i|$, with value $0$ on the kernel.
--   - **Support inclusion** $\operatorname{supp}\rho\subseteq\operatorname{supp}\sigma$: every vector annihilated by $\sigma$ is annihilated by $\rho$.
--   - **Relative entropy** (p. 1), in bits: $S(\rho\|\sigma)=\operatorname{Tr}\rho(\log_2\rho-\log_2\sigma)$.
--
--   **Formalization Note** $A^{-1/2}$ is `cfc (x ↦ x ^ (-1/2 : ℝ))`; since `0 ^ (-1/2) = 0` in Lean, this is exactly the generalized inverse. The relative entropy is real-valued: it is the paper's value when $\operatorname{supp}\rho\subseteq\operatorname{supp}\sigma$; the paper's value is $+\infty$ otherwise, and every statement of the mission that uses it assumes the support inclusion.
-- source:
--   L. Zhang, Conditional mutual information and self-commutator, arXiv:1212.5023v2, Section 1 (p. 1), Theorem 1.1 (p. 3), Theorem 2.1 (p. 4)

import Mathlib

open scoped Matrix ComplexOrder

noncomputable section

namespace ZhangCMISelfComm

/-!
# Matrix square root, generalized inverse square root, base-2 logarithm, relative entropy

L. Zhang, *Conditional mutual information and self-commutator*, arXiv:1212.5023v2, Section 1
(p. 1) and Theorem 1.1 / Theorem 2.1 (pp. 3-4).

Operators on a finite-dimensional complex Hilbert space are complex matrices indexed by a finite
type. Matrix functions are taken by Mathlib's continuous functional calculus `cfc`: for a
Hermitian `A = Σ λ |v⟩⟨v|`, `f(A) = Σ f(λ) |v⟩⟨v|`.
-/

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `A^{1/2}`, by functional calculus (for positive semidefinite `A`, its positive semidefinite
square root). -/
def msqrt (A : Matrix n n ℂ) : Matrix n n ℂ := cfc Real.sqrt A

/-- The generalized inverse square root `A^{-1/2}` (p. 4: `ρ_B^{-1/2}`; p. 3: `Φ(σ)^{-1/2}`):
`λ^{-1/2}` on the positive eigenvalues and `0` on the kernel, computed by functional calculus with
`x ↦ x ^ (-1/2 : ℝ)`; `Real.zero_rpow` gives `0 ^ (-1/2) = 0`, so the kernel is sent to `0`.
No invertibility is assumed anywhere. -/
def minvsqrt (A : Matrix n n ℂ) : Matrix n n ℂ := cfc (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) A

/-- The base-2 matrix logarithm `log₂ A` by functional calculus; `Real.logb 2 0 = 0`, so it is `0`
on the kernel of a positive semidefinite `A`. -/
def mlog2 (A : Matrix n n ℂ) : Matrix n n ℂ := cfc (Real.logb 2) A

/-- Support inclusion `supp ρ ⊆ supp σ`, stated as `ker σ ⊆ ker ρ` (equivalent for Hermitian
matrices). -/
def SuppLE (ρ σ : Matrix n n ℂ) : Prop := ∀ v : n → ℂ, σ *ᵥ v = 0 → ρ *ᵥ v = 0

/-- Relative entropy in bits, `S(ρ‖σ) = Tr(ρ (log₂ ρ − log₂ σ))` (p. 1), real part of the trace.
This is the paper's value when `supp ρ ⊆ supp σ` (`SuppLE ρ σ`); the paper's value is `+∞`
otherwise, and every statement of this mission that uses `relEntropy` assumes `SuppLE`. -/
def relEntropy (ρ σ : Matrix n n ℂ) : ℝ := (ρ * (mlog2 ρ - mlog2 σ)).trace.re

end ZhangCMISelfComm


