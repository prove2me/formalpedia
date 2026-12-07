-- Prove2me | Definitions.hex_a1.hex_b3.Def_SharpQMix_Matrix
-- name    : SharpQMix_Matrix
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:41:47.605762+00:00
-- url     : https://prove2.me/theorems/a1b34334-c29c-5111-8e0b-8a8c62bce07b
-- title:
--   Density matrices, operator norm $\|X\|$, matrix logarithm, commutator, projections $\{T>S\}$, $P_t$, Hamiltonian evolution, Shannon entropy $h$
-- statement:
--   Operators on a finite-dimensional complex Hilbert space are square matrices. The following objects are used throughout.
--
--   1. A **density matrix** is a positive semidefinite matrix $\rho$ with $\operatorname{Tr}\rho=1$.
--   2. The **operator norm** $\|X\|$ is the norm of $X$ acting on $\mathbb C^n$ with the Euclidean norm (the largest singular value).
--   3. The **matrix logarithm** $\log X$ of a positive semidefinite $X$ is $\log$ applied to its eigenvalues on $\operatorname{supp}X$, and $0$ on $\ker X$.
--   4. The **commutator** is $[X,Y]=XY-YX$.
--   5. For self-adjoint $T,S$, $\{T>S\}:=\mathbf 1_{(0,\infty)}(T-S)$ is the spectral projection of $T-S$ onto its strictly positive part, and $P_t:=\{\rho>t\sigma\}$ for $t\ge 0$.
--   6. **Hamiltonian evolution** of $X$ under a Hermitian $H$ is $e^{itH}Xe^{-itH}$.
--   7. The **Shannon entropy** of a probability vector is $h(\{p_i\})=-\sum_i p_i\log p_i$ with the natural logarithm and $0\log 0=0$.
--
--   These are the finite-dimensional objects of the exact commutator representation (8), Lemma 1's consequences (15)–(16) and Theorem 2.
--
--   **Formalization Note** The logarithm and the projection $\{T>S\}$ are Mathlib's continuous functional calculus `cfc` applied to `Real.log` (with `Real.log 0 = 0`) and to the indicator of $(0,\infty)$; on a finite spectrum every function is continuous, so neither is a junk value on self-adjoint arguments. The operator norm is the norm of `Matrix.toEuclideanCLM X`, not Mathlib's default entrywise norm. The exponential is `NormedSpace.exp`.
-- source:
--   A. Stottmeister, Sharp Quantum Entropy Mixing Rates and the Operator Layer Cake Theorem, arXiv:2609.39814v1, p. 1 (norms), p. 2 (definition of {T > S} and P_t, Eq. (8)), p. 3 (Hamiltonian evolution, Shannon entropy h)

import Mathlib

/-!
# Finite-dimensional objects: density matrices, operator norm, logarithm, `{T > S}`, Shannon entropy

A. Stottmeister, *Sharp Quantum Entropy Mixing Rates and the Operator Layer Cake Theorem*,
arXiv:2609.39814v1, p. 1 (norms, `h₂`), p. 2 ("An exact commutator representation": `{T > S}`,
`P_t`), p. 3 (Hamiltonian evolution, Shannon entropy `h`).

Operators on a finite-dimensional Hilbert space are complex square matrices indexed by a finite
type. The logarithm is natural throughout.
-/

open Matrix
open scoped ComplexOrder

namespace SharpQMix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A **density matrix**: positive semidefinite with trace one. -/
def IsDensity (ρ : Matrix n n ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- The **operator norm** `‖X‖` of a matrix: the norm of `X` acting on the Euclidean space
`ℂⁿ` (its largest singular value; the largest `|eigenvalue|` of a Hermitian `X`). -/
noncomputable def opNorm (X : Matrix n n ℂ) : ℝ :=
  ‖Matrix.toEuclideanCLM (𝕜 := ℂ) X‖

/-- The **matrix logarithm** `log X` through the continuous functional calculus with Mathlib's
`Real.log` (`Real.log 0 = 0`): for positive semidefinite `X` this is `log X` on `supp X` and `0`
on `ker X`. -/
noncomputable def matLog (X : Matrix n n ℂ) : Matrix n n ℂ :=
  cfc Real.log X

/-- The **commutator** `[X, Y] = XY − YX`. -/
def comm (X Y : Matrix n n ℂ) : Matrix n n ℂ :=
  X * Y - Y * X

/-- `{T > S} := 1_{(0,∞)}(T − S)`: the spectral projection of the self-adjoint `T − S` onto its
strictly positive part (p. 2). -/
noncomputable def gtProj (T S : Matrix n n ℂ) : Matrix n n ℂ :=
  cfc ((Set.Ioi (0 : ℝ)).indicator (fun _ => (1 : ℝ))) (T - S)

/-- `P_t := {ρ > tσ}` (Eq. (8), p. 2). -/
noncomputable def layerProj (ρ σ : Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ :=
  gtProj ρ ((t : ℂ) • σ)

/-- Hamiltonian evolution `X ↦ e^{itH} X e^{−itH}` (p. 3). -/
noncomputable def evolve (Hm : Matrix n n ℂ) (t : ℝ) (X : Matrix n n ℂ) : Matrix n n ℂ :=
  NormedSpace.exp ((Complex.I * (t : ℂ)) • Hm) * X * NormedSpace.exp ((-(Complex.I * (t : ℂ))) • Hm)

/-- The **Shannon entropy** `h({pᵢ}) = −∑ᵢ pᵢ log pᵢ` (natural logarithm, `0 log 0 = 0`), p. 3. -/
noncomputable def shannon {m : Type*} [Fintype m] (p : m → ℝ) : ℝ :=
  ∑ i, Real.negMulLog (p i)

end SharpQMix


