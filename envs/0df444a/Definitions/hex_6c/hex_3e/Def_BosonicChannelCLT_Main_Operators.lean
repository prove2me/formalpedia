-- Prove2me | Definitions.hex_6c.hex_3e.Def_BosonicChannelCLT_Main_Operators
-- name    : BosonicChannelCLT_Main_Operators
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:34:48.512613+00:00
-- url     : https://prove2.me/theorems/6c3e3338-7bf5-501a-9d00-84c62d1e4e6e
-- title:
--   Trace-class operators, states, quantum channels, tensor powers and von Neumann entropy on $\ell^2(\iota)$
-- statement:
--   General operator layer. An operator $A$ on the separable Hilbert space $\ell^2(\iota)$ with orthonormal basis $\{|i\rangle\}_{i\in\iota}$ is represented by its matrix $A_{ij}=\langle i|A|j\rangle$.
--
--   1. **Products and trace.** $(AB)_{ij}=\sum_k A_{ik}B_{kj}$ and $\operatorname{Tr}A=\sum_i A_{ii}$.
--   2. **Trace norm.** For a finite matrix $B$, $\|B\|_1=\sup_{U\ \mathrm{unitary}}|\operatorname{Tr}(UB)|$ (the sum of its singular values). For an infinite matrix, $\|A\|_1\in[0,\infty]$ is the supremum of $\|P_sAP_s\|_1$ over finite coordinate sets $s$, where $P_sAP_s$ is the compression of $A$ to $s$. This equals $\operatorname{Tr}\sqrt{A^\dagger A}$, and $A$ is **trace class** when $\|A\|_1<\infty$.
--   3. **Positivity and states.** $A$ is **positive** when every finite compression is positive semidefinite. A **state** is a positive trace-class operator of trace one.
--   4. **Channels.** A map $\mathcal N$ on operators is a **quantum channel** if it maps trace-class operators to trace-class operators and, on them, is linear, trace preserving and completely positive: for every $k$, $\mathrm{id}_k\otimes\mathcal N$ maps positive trace-class operators on $\ell^2(\iota)\otimes\mathbb C^k$ to positive operators.
--   5. **Tensor products.** On $n$ modes, $\ell^2(\{0,\dots,n-1\}\to\mathbb N)$, the product operator has entries $\langle m|T_1\otimes\cdots\otimes T_n|m'\rangle=\prod_j\langle m_j|T_j|m'_j\rangle$. A channel $\mathcal P$ on $n$ modes is the **tensor power** $\mathcal N^{\otimes n}$ if $\mathcal P(T_1\otimes\cdots\otimes T_n)=\mathcal N(T_1)\otimes\cdots\otimes\mathcal N(T_n)$ for all trace-class $T_j$.
--   6. **Entropy.** For a positive operator with spectral decomposition $\rho=\sum_i\lambda_i|e_i\rangle\langle e_i|$,
--   $$S(\rho)=-\operatorname{Tr}\rho\log\rho=\sum_i-\lambda_i\log\lambda_i\in[0,\infty].$$
--
--   These are the objects of the paper's Preliminaries: $\mathcal T(\mathcal H)$, states, channels $\mathcal N:\mathcal T(\mathcal H)\to\mathcal T(\mathcal H)$, and the von Neumann entropy.
--
--   **Formalization Note** Matrices are `Matrix ι ι ℂ` with sums written as `tsum`. A channel is a function on all matrices; only its values on trace-class matrices are constrained. Complete positivity is $k$-positivity for every finite ancilla dimension. `tensorPow N n` is a chosen channel with the product property; it is `0` if no such channel exists, but one always exists, and it is unique on trace-class operators because products span a trace-norm dense subspace and channels are trace-norm continuous. `vnEntropy` is an infimum over spectral decompositions, all of which give the same value. The eigenvectors are indexed by $\mathbb N$, and only those with nonzero eigenvalue are required to be orthonormal.
-- source:
--   H. Mehrabi, L. Lami, M. M. Wilde, Central Limit Theorem for Bosonic Quantum Channels, arXiv:2605.16782v1, Preliminaries, p. 2 (trace-class operators, states, channels), p. 7 Eq. (24) (trace norm), p. 2 (von Neumann entropy)

import Mathlib

/-!
# Trace-class operators, states and quantum channels as infinite matrices

General operator layer of the mission *Central Limit Theorem for Bosonic Quantum Channels*
(Mehrabi, Lami, Wilde, arXiv:2605.16782v1, Preliminaries, p. 2).

An operator on the separable Hilbert space `ℓ²(ι)` (orthonormal basis `|i⟩`, `i : ι`) is
represented by its matrix `A i j = ⟨i|A|j⟩`, an element of `Matrix ι ι ℂ` (the index type may be
infinite; only entries are used, never `Fintype` matrix products).

* `compress s A` is the finite compression `P_s A P_s` to the coordinates `s`.
* `traceNorm A = ‖A‖₁ ∈ [0, ∞]` is the supremum over finite compressions of their trace norms,
  `‖B‖₁ = sup_{U unitary} |Tr(UB)|`.  For the matrix of a bounded operator this is `Tr √(A†A)`;
  it is `< ∞` exactly for trace-class operators.
* `trace A = ∑ᵢ A i i`; `mmul A B` is the matrix product with entries `∑ₖ A i k B k j`.
* `IsPositive A`: every finite compression is positive semidefinite.
* A **state** is a positive trace-class operator with trace one.
* A **channel** is a map on operators that, restricted to trace-class operators, is linear,
  trace preserving and completely positive (`k`-positive for every finite ancilla `Fin k`).
* Tensor products of operators on `ℓ²(Fin n → ℕ)` (`n` modes) and the tensor power of a
  channel (`IsTensorPower`).
* The von Neumann entropy `S(ρ) = ∑ᵢ η(λᵢ)` of a positive operator, `η(x) = −x log x`, read off
  any spectral decomposition `ρ = ∑ᵢ λᵢ |eᵢ⟩⟨eᵢ|`.
-/

noncomputable section

open scoped ENNReal ComplexConjugate ComplexOrder

namespace BosonicChannelCLT.Main

attribute [local instance] Classical.propDecidable

variable {ι : Type*}

/-- Matrix product of (possibly infinite) matrices: `(AB)ᵢⱼ = ∑ₖ Aᵢₖ Bₖⱼ`. -/
def mmul {κ : Type*} (A : Matrix ι κ ℂ) (B : Matrix κ ι ℂ) : Matrix ι ι ℂ :=
  fun i j => ∑' k, A i k * B k j

/-- Trace `Tr A = ∑ᵢ Aᵢᵢ`. -/
def trace (A : Matrix ι ι ℂ) : ℂ := ∑' i, A i i

/-- Finite compression `P_s A P_s` of `A` to the coordinates in the finite set `s`. -/
def compress (s : Finset ι) (A : Matrix ι ι ℂ) : Matrix s s ℂ :=
  fun i j => A i j

/-- Trace norm of a finite matrix: `‖B‖₁ = sup_{U unitary} |Tr(UB)|` (the sum of the singular
values of `B`). -/
def finTraceNorm {s : Type*} [Fintype s] [DecidableEq s] (B : Matrix s s ℂ) : ℝ≥0∞ :=
  ⨆ U ∈ Matrix.unitaryGroup s ℂ, ‖(U * B).trace‖ₑ

/-- Trace norm `‖A‖₁ = Tr √(A†A) ∈ [0, ∞]`, computed as the supremum of the trace norms of the
finite compressions `P_s A P_s`. -/
def traceNorm (A : Matrix ι ι ℂ) : ℝ≥0∞ :=
  ⨆ s : Finset ι, finTraceNorm (compress s A)

/-- `A` is (the matrix of) a trace-class operator on `ℓ²(ι)`. -/
def IsTraceClass (A : Matrix ι ι ℂ) : Prop := traceNorm A < ∞

/-- `A` is a positive (positive semidefinite) operator: every finite compression is positive
semidefinite. -/
def IsPositive (A : Matrix ι ι ℂ) : Prop := ∀ s : Finset ι, (compress s A).PosSemidef

/-- A **state** (density operator): positive, trace class, trace one. -/
def IsState (ρ : Matrix ι ι ℂ) : Prop := IsTraceClass ρ ∧ IsPositive ρ ∧ trace ρ = 1

/-- The ket-bra `|i⟩⟨j|`. -/
def ketBra (i j : ι) : Matrix ι ι ℂ := fun k l => if k = i ∧ l = j then 1 else 0

/-- Ampliation `id_k ⊗ N` of a map `N` on operators of `ℓ²(ι)` to `ℓ²(ι) ⊗ ℂᵏ`: the map acts on
each block `X^{ab} = (X_{(i,a),(j,b)})_{i,j}`. -/
def ampliate (k : ℕ) (N : Matrix ι ι ℂ → Matrix ι ι ℂ) (X : Matrix (ι × Fin k) (ι × Fin k) ℂ) :
    Matrix (ι × Fin k) (ι × Fin k) ℂ :=
  fun p q => N (fun i j => X (i, p.2) (j, q.2)) p.1 q.1

/-- `N` is a **quantum channel** on the trace-class operators of `ℓ²(ι)`: it maps trace-class
operators to trace-class operators, is linear and trace preserving on them, and is completely
positive (`id_k ⊗ N` maps positive trace-class operators to positive operators, for every `k`).
Values of `N` on non-trace-class matrices are irrelevant. -/
structure IsChannel (N : Matrix ι ι ℂ → Matrix ι ι ℂ) : Prop where
  traceClass : ∀ T, IsTraceClass T → IsTraceClass (N T)
  map_add : ∀ S T, IsTraceClass S → IsTraceClass T → N (S + T) = N S + N T
  map_smul : ∀ (c : ℂ) T, IsTraceClass T → N (c • T) = c • N T
  trace_eq : ∀ T, IsTraceClass T → trace (N T) = trace T
  completelyPositive : ∀ (k : ℕ) (X : Matrix (ι × Fin k) (ι × Fin k) ℂ),
    IsTraceClass X → IsPositive X → IsPositive (ampliate k N X)

/-- Tensor product `T₁ ⊗ ⋯ ⊗ Tₙ` of single-mode operators, an operator on `ℓ²(Fin n → ℕ)`:
`⟨m|⊗ⱼTⱼ|m'⟩ = ∏ⱼ ⟨mⱼ|Tⱼ|m'ⱼ⟩`. -/
def tensorProd {n : ℕ} (T : Fin n → Matrix ℕ ℕ ℂ) : Matrix (Fin n → ℕ) (Fin n → ℕ) ℂ :=
  fun m m' => ∏ j, T j (m j) (m' j)

/-- `P` is the tensor power `N^{⊗n}` of the single-mode channel `N`: a channel on `n` modes with
`P(T₁ ⊗ ⋯ ⊗ Tₙ) = N(T₁) ⊗ ⋯ ⊗ N(Tₙ)` for all trace-class `Tⱼ`. (Product operators span a
trace-norm dense subspace and channels are trace-norm continuous, so `P` is unique on trace-class
operators.) -/
def IsTensorPower (N : Matrix ℕ ℕ ℂ → Matrix ℕ ℕ ℂ) (n : ℕ)
    (P : Matrix (Fin n → ℕ) (Fin n → ℕ) ℂ → Matrix (Fin n → ℕ) (Fin n → ℕ) ℂ) : Prop :=
  IsChannel P ∧ ∀ T : Fin n → Matrix ℕ ℕ ℂ, (∀ j, IsTraceClass (T j)) →
    P (tensorProd T) = tensorProd (fun j => N (T j))

/-- The tensor power channel `N^{⊗n}` (a choice of `P` with `IsTensorPower N n P`; `0` if none
exists). -/
def tensorPow (N : Matrix ℕ ℕ ℂ → Matrix ℕ ℕ ℂ) (n : ℕ) :
    Matrix (Fin n → ℕ) (Fin n → ℕ) ℂ → Matrix (Fin n → ℕ) (Fin n → ℕ) ℂ :=
  if h : ∃ P, IsTensorPower N n P then Classical.choose h else fun _ => 0

/-- `ρ = ∑ᵢ λᵢ |eᵢ⟩⟨eᵢ|` (entrywise convergent) with `λᵢ ≥ 0` and the vectors `eᵢ` with `λᵢ ≠ 0`
orthonormal: a spectral decomposition of the positive operator `ρ` (eigenvalue `0` terms carry
no constraint). -/
def IsSpectralDecomp (ρ : Matrix ι ι ℂ) (lam : ℕ → ℝ) (e : ℕ → ι → ℂ) : Prop :=
  (∀ i, 0 ≤ lam i) ∧
  (∀ i j, lam i ≠ 0 → lam j ≠ 0 → ∑' k, conj (e i k) * e j k = if i = j then 1 else 0) ∧
  (∀ k l, HasSum (fun i => (lam i : ℂ) * e i k * conj (e i l)) (ρ k l))

/-- Von Neumann entropy `S(ρ) = −Tr ρ log ρ = ∑ᵢ −λᵢ log λᵢ ∈ [0, ∞]` (natural logarithm) of a
state, computed from a spectral decomposition (the nonzero eigenvalues with multiplicity are
determined by `ρ`, so every decomposition gives the same value; `⊤` if there is none). -/
def vnEntropy (ρ : Matrix ι ι ℂ) : ℝ≥0∞ :=
  ⨅ (lam : ℕ → ℝ) (e : ℕ → ι → ℂ) (_ : IsSpectralDecomp ρ lam e),
    ∑' i, ENNReal.ofReal (-(lam i) * Real.log (lam i))

end BosonicChannelCLT.Main


