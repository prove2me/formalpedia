-- Prove2me | Definitions.hex_22.hex_3f.Def_IntrinsicCutCost_Quantum
-- name    : IntrinsicCutCost_Quantum
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:14:56.035089+00:00
-- url     : https://prove2.me/theorems/223fd1a0-29f6-5bb5-9af9-961a400616de
-- title:
--   Qubit registers: embedded operators, partial trace, entropy, fidelity, vectorization
-- statement:
--   Qubits are labelled by a finite set $X$; an operator on the register is a complex matrix indexed by computational basis configurations $x:X\to\{0,1\}$. This module fixes the finite-dimensional quantum-information primitives used throughout the mission.
--
--   1. For a finite set $S\subseteq X$ and an operator $M$ on the qubits of $S$, $M\otimes I_{X\setminus S}$ is the operator with entries $M(x|_S,y|_S)$ when $x$ and $y$ agree off $S$, and $0$ otherwise.
--   2. The **partial trace** keeping the qubits of $U$ is $(\operatorname{Tr}_{U^c}M)(a,b)=\sum_c M(a\sqcup c,\,b\sqcup c)$.
--   3. A **density operator** is positive semidefinite with unit trace. The **von Neumann entropy** in bits is $S(\rho)=-\operatorname{Tr}\rho\log_2\rho=-\sum_\lambda\lambda\log_2\lambda$ over the eigenvalues.
--   4. The **squared fidelity** is $F(\rho,\sigma)=\big(\operatorname{Tr}\sqrt{\sqrt\sigma\,\rho\sqrt\sigma}\big)^2$ (eq. (3.14)).
--   5. The unnormalized **vectorization** of an operator $M$ is $|M\rangle\!\rangle=(M\otimes I)\sum_z|z\rangle|z\rangle$, a vector on (system, reference) configurations with entries $M(x,x')$; reshaping it across a cut $(U,U')\,|\,(U^c,(U^c)')$ gives a matrix whose singular values are the Schmidt coefficients across that cut.
--   6. The single-qubit Pauli matrices $I,X,Z,Y=iXZ$ are labelled by their binary pair $(x,z)$.
--
--   These are the objects in which the mission's statements about entropies, Schmidt spectra and fidelities are phrased.
--
--   **Formalization Note** The entropy and the matrix square root are defined through the spectral decomposition of a Hermitian matrix; on a non-Hermitian argument (never used) they return the junk value $0$.
-- source:
--   Chia-Tung Chu, The Intrinsic Cost of Quantum Syndrome Extraction, arXiv:2609.39705v2, Section 2.1, p. 12; Section 3.2, p. 15 (vectorization, Schmidt rank); eqs. (3.13)-(3.14), p. 19

import Mathlib

/-!
Finite-dimensional quantum-information primitives on qubit registers, used throughout the
mission "The Intrinsic Cost of Quantum Syndrome Extraction" (Chu, arXiv:2609.39705v2).

A register of qubits labelled by a finite type `X` has the computational basis `X → Fin 2`;
operators are complex matrices indexed by `X → Fin 2`.  This module provides:
* `embedOp S M` — an operator `M` on the qubits of a finite set `S`, tensored with the identity
  on all other qubits;
* `restrictCfg`, `glueCfg` — restriction and gluing of basis configurations;
* `ptrace U M` — the partial trace keeping the qubits of `U` (tracing out `Uᶜ`);
* `vnEntropy M` — the von Neumann entropy in bits, `−Tr M log₂ M`;
* `hsqrt` and `fidelity` — the matrix square root of a Hermitian positive matrix and the
  squared fidelity `(Tr √(√σ ρ √σ))²` (eq. (3.14), p. 19);
* `IsDensity` — density operators.
-/

noncomputable section

namespace IntrinsicCutCost

open Matrix ComplexOrder

/-- Restriction of a basis configuration of the register `X` to the qubits of `S`. -/
def restrictCfg {X : Type*} (S : Finset X) (x : X → Fin 2) : ↥S → Fin 2 :=
  fun s => x s

/-- `embedOp S M`: the operator `M` acting on the qubits of `S`, tensored with the identity on
every qubit outside `S`.  Entry `(x, y)` is `M (x|_S) (y|_S)` if `x` and `y` agree off `S`, and
`0` otherwise. -/
def embedOp {X : Type*} [DecidableEq X] (S : Finset X)
    (M : Matrix (↥S → Fin 2) (↥S → Fin 2) ℂ) : Matrix (X → Fin 2) (X → Fin 2) ℂ :=
  fun x y => by
    classical
    exact if (∀ w, w ∉ S → x w = y w) then M (restrictCfg S x) (restrictCfg S y) else 0

/-- Gluing a configuration of the qubits in `U` with a configuration of the qubits outside `U`. -/
def glueCfg {X : Type*} (U : Finset X) (a : ↥U → Fin 2) (c : {x : X // x ∉ U} → Fin 2) :
    X → Fin 2 := fun x => by
  classical
  exact if h : x ∈ U then a ⟨x, h⟩ else c ⟨x, h⟩

/-- Partial trace over the complement of `U`: the reduced operator on the qubits of `U`,
`(Tr_{Uᶜ} M)(a, b) = ∑_c M (a ⊔ c, b ⊔ c)`. -/
noncomputable def ptrace {X : Type*} [Fintype X] [DecidableEq X] (U : Finset X)
    (M : Matrix (X → Fin 2) (X → Fin 2) ℂ) : Matrix (↥U → Fin 2) (↥U → Fin 2) ℂ :=
  fun a b => ∑ c : ({x : X // x ∉ U} → Fin 2), M (glueCfg U a c) (glueCfg U b c)

/-- Density operators: positive semidefinite with unit trace. -/
def IsDensity {n : Type*} [Fintype n] [DecidableEq n] (ρ : Matrix n n ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- Von Neumann entropy in bits, `S(M) = −∑ λ log₂ λ` over the eigenvalues of a Hermitian
matrix (with `0 log 0 = 0`).  It is only applied to density operators; on a non-Hermitian matrix
the value is the junk value `0`. -/
noncomputable def vnEntropy {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) : ℝ :=
  if h : M.IsHermitian then (∑ i, Real.negMulLog (h.eigenvalues i)) / Real.log 2 else 0

/-- Square root of a Hermitian matrix through its spectral decomposition,
`U diag(√λ) U*` (equal to the positive square root on positive semidefinite matrices; junk `0`
on non-Hermitian matrices, where it is never used). -/
noncomputable def hsqrt {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    Matrix n n ℂ :=
  if h : A.IsHermitian then
    (h.eigenvectorUnitary : Matrix n n ℂ) *
      Matrix.diagonal (fun i => ((Real.sqrt (h.eigenvalues i) : ℝ) : ℂ)) *
      star (h.eigenvectorUnitary : Matrix n n ℂ)
  else 0

/-- Squared (Uhlmann) fidelity `F(ρ, σ) = (Tr √(√σ ρ √σ))²` (eq. (3.14), p. 19). -/
noncomputable def fidelity {n : Type*} [Fintype n] [DecidableEq n] (ρ σ : Matrix n n ℂ) : ℝ :=
  (Complex.re (Matrix.trace (hsqrt (hsqrt σ * ρ * hsqrt σ)))) ^ 2

/-- Unnormalized vectorization `|M⟩⟩ = (M ⊗ I) ∑_z |z⟩|z⟩` of an operator on the register `X`:
the vector on (system, reference) configurations with entries `|M⟩⟩(x, x') = M x x'`. -/
def vecOp {X : Type*} (M : Matrix (X → Fin 2) (X → Fin 2) ℂ) :
    ((X → Fin 2) × (X → Fin 2)) → ℂ :=
  fun p => M p.1 p.2

/-- The matrix of a vector on (system, reference) configurations reshaped across the cut
`(U, U′) | (Uᶜ, (Uᶜ)′)`: rows are the system and reference configurations on `U`, columns those
on `Uᶜ`.  Its singular values are the Schmidt coefficients of the vector across the cut. -/
def cutMatrix {X : Type*} (U : Finset X)
    (v : ((X → Fin 2) × (X → Fin 2)) → ℂ) :
    Matrix ((↥U → Fin 2) × (↥U → Fin 2))
      (({x : X // x ∉ U} → Fin 2) × ({x : X // x ∉ U} → Fin 2)) ℂ :=
  fun a c => v (glueCfg U a.1 c.1, glueCfg U a.2 c.2)

/-- The 2×2 single-qubit Pauli matrices `I, X, Y, Z` indexed by their binary label `(x, z)`:
`(0,0) ↦ I`, `(1,0) ↦ X`, `(0,1) ↦ Z`, `(1,1) ↦ Y = i X Z`. -/
def pauli1 (x z : ZMod 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun a b =>
    (if x = 1 ∧ z = 1 then Complex.I else 1) *
      (if (a : ℕ) = ((b : ℕ) + x.val) % 2 then 1 else 0) *
      (if z = 1 ∧ (b : ℕ) = 1 then -1 else 1)

end IntrinsicCutCost

end


