-- Prove2me | Definitions.hex_05.hex_67.Def_TomamichelThesis_UCR_Operators
-- name    : TomamichelThesis_UCR_Operators
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T14:31:30.317835+00:00
-- url     : https://prove2.me/theorems/05679a62-c393-5a52-8bd7-b85043cddaf7
-- title:
--   Sub-normalized, normalized and pure states, projectors, square roots, trace and operator norms, isometries, the generalized fidelity and the purified distance
-- statement:
--   A finite-dimensional Hilbert space $\mathcal H_A$ is $\mathbb C^a$ for a finite index type $a$; a multipartite operator is a matrix indexed by the product of the index types (Kronecker order). $X\le Y$ means $Y-X$ is positive semi-definite.
--
--   * **States** (p. 35): $\mathcal S_\le(\mathcal H)=\{\rho\ge0:0<\operatorname{tr}\rho\le1\}$ and $\mathcal S_=(\mathcal H)=\{\rho\ge0:\operatorname{tr}\rho=1\}$; $\rho$ is **pure** if $\rho=|\psi\rangle\langle\psi|$ for a vector $\psi$.
--   * A **projector** satisfies $\Pi^\dagger=\Pi=\Pi^2$.
--   * $\sqrt A$ is the positive square root of $A\ge0$ (spectral calculus); $\|X\|_1=\operatorname{tr}\sqrt{X^\dagger X}$ is the trace norm and $\|X\|_\infty$ the operator norm (largest singular value).
--   * An **isometry** (embedding) $V:\mathcal H\to\mathcal H'$ satisfies $V^\dagger V=1$.
--   * **Generalized fidelity** (Definition 3.2, p. 48): $F(\rho,\tau)=\sup\|\sqrt{\bar\rho}\sqrt{\bar\tau}\|_1$ over all embeddings $V$ of $\mathcal H$ into finite-dimensional $\mathcal H'$ and all $\bar\rho,\bar\tau\in\mathcal S_=(\mathcal H')$ with $V^\dagger\bar\rho V=\rho$, $V^\dagger\bar\tau V=\tau$ (root fidelity).
--   * **Purified distance** (Definition 3.3, p. 49): $P(\rho,\tau)=\sqrt{1-F(\rho,\tau)^2}$.
-- source:
--   M. Tomamichel, A Framework for Non-Asymptotic Quantum Information Theory, arXiv:1203.2142v2, Section 2.1 (pp. 31–33), Section 2.2.1 (p. 35), Definition 3.2 (p. 48), Definition 3.3 (p. 49)

import Mathlib
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_dd.hex_1e.Def_TomamichelThesis_MinMax_Operators
import Definitions.hex_9d.hex_1f.Def_TomamichelThesis_Smooth_Operators

open Matrix
open scoped Kronecker ComplexOrder

namespace TomamichelThesis.UCR

/-!
# States, square roots, trace and operator norms, the generalized fidelity and the purified distance

M. Tomamichel, *A Framework for Non-Asymptotic Quantum Information Theory*, arXiv:1203.2142v2,
Section 2.1 (pp. 31–33), Section 2.2.1 (p. 35), Definition 3.2 (p. 48), Definition 3.3 (p. 49).

* A finite-dimensional Hilbert space `H_A` is `ℂ^a` for a finite index type `a`; operators on it
  are `Matrix a a ℂ`. A multipartite operator is indexed by the product of the index types
  (Mathlib's Kronecker convention `⊗ₖ`); a tripartite operator on `H_A ⊗ H_B ⊗ H_C` is indexed by
  `(a × b) × c`. The partial traces are the published `WildeQIT.partialTraceRight` (trace over the
  right factor) and `WildeQIT.partialTraceLeft` (trace over the left factor).
* The operator inequality `X ≤ Y` is `(Y - X).PosSemidef`.
-/

/-- A pure operator: `ρ = |ψ⟩⟨ψ|` for a vector `ψ` (rank at most one; for a sub-normalized `ρ`,
`ψ ≠ 0` and `‖ψ‖² = tr ρ ≤ 1`). -/
def IsPure {n : Type} (ρ : Matrix n n ℂ) : Prop :=
  ∃ ψ : n → ℂ, ρ = Matrix.vecMulVec ψ (star ψ)

/-- An orthogonal projector: `Π† = Π` and `Π² = Π`. -/
def IsProjector {n : Type} [Fintype n] (Q : Matrix n n ℂ) : Prop :=
  Qᴴ = Q ∧ Q * Q = Q

section
open scoped Matrix.Norms.L2Operator

end

end TomamichelThesis.UCR


