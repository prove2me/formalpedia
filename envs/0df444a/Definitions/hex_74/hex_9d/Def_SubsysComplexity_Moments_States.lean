-- Prove2me | Definitions.hex_74.hex_9d.Def_SubsysComplexity_Moments_States
-- name    : SubsysComplexity_Moments_States
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:16:44.338793+00:00
-- url     : https://prove2.me/theorems/749d2be7-28a1-554b-88fb-ab38ba53f1ef
-- title:
--   Density matrices, partial trace over $B$, overlap $\operatorname{tr}(\rho\sigma)$, trace distance, fidelity, tensor powers and cycle statistics
-- statement:
--   This module fixes the finite-dimensional quantum notation of Appendix C of the paper. The system is bipartitioned as $A\otimes B$ with $\mathbb C^{D}=\mathbb C^{D_A}\otimes\mathbb C^{D_B}$; the computational basis of the whole system is the product of a basis of $A$ and a basis of $B$, so $D=D_AD_B$.
--
--   1. A **density matrix** (state) is a positive semidefinite matrix of trace one.
--   2. For a vector $|\psi\rangle$, $|\psi\rangle\langle\psi|$ is the rank-one operator with entries $\psi_i\overline{\psi_j}$.
--   3. The **partial trace over $B$** is $(\operatorname{tr}_B X)_{aa'}=\sum_b X_{(a,b),(a',b)}$, and the **reduced state** of the evolved pure state is
--   $$\rho=\operatorname{tr}_B\big(U|\psi\rangle\langle\psi|U^\dagger\big).$$
--   4. The **overlap** of two density matrices is $\operatorname{tr}(\rho\sigma)$.
--   5. The **trace norm** is $\|X\|_1=\operatorname{tr}\sqrt{X^\dagger X}$ (the sum of the singular values), the **Hilbert–Schmidt norm** is $\|X\|_2=\sqrt{\operatorname{tr}X^\dagger X}$, and (Eq. (C.11))
--   $$D(\rho,\sigma)=\tfrac12\|\rho-\sigma\|_1,\qquad F(\rho,\sigma)=\|\sqrt\rho\sqrt\sigma\|_1^2,$$
--   with $\sqrt{\cdot}$ the positive semidefinite square root.
--   6. The **$k$-fold tensor power** $X^{\otimes k}$ acts on $(\mathbb C^{n})^{\otimes k}$ with entries $\prod_{t=1}^k X_{i_tj_t}$.
--   7. For a permutation $\pi\in S_k$, $\lambda(\pi)\vdash k$ is its **cycle type including fixed points** (parts of size $1$), so its parts sum to $k$, and $\ell(\pi)$ is its number of cycles, fixed points included.
--
--   These are the objects in which the moment identities and bounds of the mission are written.
--
--   **Formalization Note** The overlap is stored as the real part of $\operatorname{tr}(\rho\sigma)$, which is real for Hermitian $\rho,\sigma$. Square roots use Mathlib's continuous functional calculus `CFC.sqrt` with the Loewner order on matrices. $\lambda(\pi)$ is Mathlib's `Equiv.Perm.partition`, which adds the fixed points to `cycleType`. The basis of $(\mathbb C^n)^{\otimes k}$ is the set of words `Fin k → ι`.
-- source:
--   Y. Fan, N. Hunter-Jones, A. Karch, S. Mittal, Sharp Transitions for Subsystem Complexity, arXiv:2510.18832v2, p. 41 (Eq. (C.11)), p. 42 (Proposition 1: ρ = tr_B(U|ψ⟩⟨ψ|U†)), p. 44 (λ(π), ℓ(π) after Eq. (C.38))

import Mathlib

/-!
# Subsystem states, overlaps, trace distance and fidelity

Fan, Hunter-Jones, Karch, Mittal, *Sharp Transitions for Subsystem Complexity*,
arXiv:2510.18832v2, Appendix C.1–C.2 (pp. 39, 41–42, 44).

The system is the bipartition `A ⊗ B` with `ℂ^D = ℂ^{D_A} ⊗ ℂ^{D_B}`; in Lean the computational
basis of the whole system is the product `ιA × ιB` of the bases of `A` and `B`, so
`D_A = card ιA`, `D_B = card ιB` and `D = card ιA * card ιB`.
-/

noncomputable section

namespace SubsysComplexity.Moments

open Matrix
open scoped Matrix ComplexOrder MatrixOrder ComplexConjugate

/-- A density matrix (quantum state): positive semidefinite with trace one. -/
def IsDensity {ι : Type} [Fintype ι] (ρ : Matrix ι ι ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- The rank-one operator `|ψ⟩⟨ψ|` of a vector `ψ`. -/
def pureProj {ι : Type} (ψ : EuclideanSpace ℂ ι) : Matrix ι ι ℂ :=
  fun i j => ψ i * conj (ψ j)

/-- The partial trace over `B`: `(tr_B X)_{a a'} = Σ_b X_{(a,b),(a',b)}`. -/
def ptraceB {ιA ιB : Type} [Fintype ιB] (X : Matrix (ιA × ιB) (ιA × ιB) ℂ) :
    Matrix ιA ιA ℂ :=
  fun a a' => ∑ b, X (a, b) (a', b)

/-- The reduced state `ρ = tr_B(U|ψ⟩⟨ψ|U†)` of the evolved pure state `U|ψ⟩` on `A`
(p. 42, Proposition 1; p. 41). -/
def reducedState {ιA ιB : Type} [Fintype ιA] [Fintype ιB]
    (U : Matrix (ιA × ιB) (ιA × ιB) ℂ) (ψ : EuclideanSpace ℂ (ιA × ιB)) : Matrix ιA ιA ℂ :=
  ptraceB (U * pureProj ψ * Uᴴ)

/-- The overlap `tr(ρσ)` of two operators, as a real number (its real part; `tr(ρσ)` is real
for Hermitian `ρ, σ`) (p. 41, "We refer to tr(ρσ) as the overlap of density matrices"). -/
def overlap {ι : Type} [Fintype ι] (ρ σ : Matrix ι ι ℂ) : ℝ :=
  (ρ * σ).trace.re

/-- The trace norm (Schatten 1-norm, sum of singular values) `‖X‖₁ = tr √(X†X)`. -/
def traceNorm {ι : Type} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) : ℝ :=
  (CFC.sqrt (Xᴴ * X)).trace.re

/-- The Hilbert–Schmidt (Schatten 2-) norm `‖X‖₂ = √(tr X†X)`. -/
def hsNorm {ι : Type} [Fintype ι] (X : Matrix ι ι ℂ) : ℝ :=
  Real.sqrt (Xᴴ * X).trace.re

/-- Trace distance `D(ρ, σ) = ½‖ρ − σ‖₁` (Eq. (C.11), p. 41). -/
def traceDistance {ι : Type} [Fintype ι] [DecidableEq ι] (ρ σ : Matrix ι ι ℂ) : ℝ :=
  traceNorm (ρ - σ) / 2

/-- Fidelity `F(ρ, σ) = ‖√ρ √σ‖₁²`, with `√·` the positive semidefinite square root
(Eq. (C.11), p. 41). -/
def fidelity {ι : Type} [Fintype ι] [DecidableEq ι] (ρ σ : Matrix ι ι ℂ) : ℝ :=
  traceNorm (CFC.sqrt ρ * CFC.sqrt σ) ^ 2

/-- The `k`-fold tensor power `X^{⊗k}`, an operator on `(ℂ^ι)^{⊗k}` whose basis is the words
`Fin k → ι`: `(X^{⊗k})_{i j} = ∏_t X_{i_t j_t}` (`X^{⊗0}` is the `1 × 1` identity). -/
def tensorPow {ι : Type} (k : ℕ) (X : Matrix ι ι ℂ) : Matrix (Fin k → ι) (Fin k → ι) ℂ :=
  fun i j => ∏ t, X (i t) (j t)

/-- The cycle type `λ(π) ⊢ k` of a permutation `π ∈ S_k` **including its fixed points** as parts
equal to `1`, so that its parts sum to `k` (p. 44, after Eq. (C.38)). -/
def cycleParts {k : ℕ} (π : Equiv.Perm (Fin k)) : Multiset ℕ :=
  π.partition.parts

/-- `ℓ(π)`: the number of cycles of `π ∈ S_k`, fixed points included (the length of `λ(π)`). -/
def numCycles {k : ℕ} (π : Equiv.Perm (Fin k)) : ℕ :=
  (cycleParts π).card

end SubsysComplexity.Moments


