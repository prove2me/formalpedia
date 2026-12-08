-- Prove2me | Definitions.hex_2e.hex_0b.Def_QEntropyRemainder_PartialTrace
-- name    : QEntropyRemainder_PartialTrace
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:26:25.506106+00:00
-- url     : https://prove2.me/theorems/2e0bbedd-8da8-5c3b-a597-4d083ada4643
-- title:
--   Partial traces $\operatorname{Tr}_1,\operatorname{Tr}_2$, one-party marginals of an $N$-party operator, and $N$-fold product states
-- statement:
--   Operators on $\mathcal H_1\otimes\mathcal H_2$ are matrices indexed by pairs $(i,k)$ ($|i\rangle\otimes|k\rangle$, first factor first), so $A\otimes B$ is the Kronecker product.
--
--   - $\rho_1=\operatorname{Tr}_2\rho_{12}$, $(\operatorname{Tr}_2\rho)_{ii'}=\sum_k\rho_{(i,k),(i',k)}$; $\rho_2=\operatorname{Tr}_1\rho_{12}$, $(\operatorname{Tr}_1\rho)_{kk'}=\sum_i\rho_{(i,k),(i,k')}$ (p. 1).
--   - For an operator $\rho$ on $\mathcal H_1\otimes\cdots\otimes\mathcal H_N$ (indexed by tuples $x=(x_1,\dots,x_N)$), the **one-party marginal** $\rho_j$ traces out every party except $j$: $(\rho_j)_{aa'}=\sum_{x:\,x_j=a}\rho_{x,\,x[j\mapsto a']}$.
--   - The **$N$-fold product** $\sigma_1\otimes\cdots\otimes\sigma_N$ has entries $\prod_j(\sigma_j)_{x_j y_j}$ (p. 2, 'with an obvious notation').
--
--   **Formalization Note** Parties are indexed $0,\dots,N-1$ (`Fin N`).
-- source:
--   E. A. Carlen, E. H. Lieb, Remainder Terms for Some Quantum Entropy Inequalities, arXiv:1402.3840v2, Section 1 (p. 1) and Theorem 2.1 (p. 2)

import Mathlib

open scoped Matrix ComplexOrder

noncomputable section

namespace QEntropyRemainder

/-!
# Partial traces, N-party marginals and N-fold product states

Carlen and Lieb, arXiv:1402.3840v2, Section 1 (p. 1) and Theorem 2.1 (p. 2).

A bipartite operator on `H₁ ⊗ H₂` is a matrix indexed by `ι × κ`; the pair `(i, k)` is the basis
vector `|i⟩ ⊗ |k⟩`, the first factor first, so that `A ⊗ B` is `Matrix.kronecker A B`.
An `N`-party operator on `H₁ ⊗ ⋯ ⊗ H_N` is a matrix indexed by the functions
`x : (j : Fin N) → ι j` (parties indexed `0, …, N−1`).
-/

/-- `ρ₁ = Tr₂ ρ₁₂`: trace out the second factor, `(Tr₂ ρ)(i, i') = Σ_k ρ((i,k),(i',k))`. -/
def ptrace2 {ι κ : Type*} [Fintype κ] (ρ : Matrix (ι × κ) (ι × κ) ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i i' => ∑ k, ρ (i, k) (i', k)

/-- `ρ₂ = Tr₁ ρ₁₂`: trace out the first factor, `(Tr₁ ρ)(k, k') = Σ_i ρ((i,k),(i,k'))`. -/
def ptrace1 {ι κ : Type*} [Fintype ι] (ρ : Matrix (ι × κ) (ι × κ) ℂ) : Matrix κ κ ℂ :=
  Matrix.of fun k k' => ∑ i, ρ (i, k) (i, k')

/-- The one-party marginal `ρ_j` of an `N`-party operator: trace out every party `k ≠ j`,
`ρ_j(a, a') = Σ_{x : x j = a} ρ(x, x[j ↦ a'])`, the sum over all configurations of the other
parties (each counted once, since `x j = a` is fixed). -/
def marginal {N : ℕ} {ι : Fin N → Type*} [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    (ρ : Matrix ((j : Fin N) → ι j) ((j : Fin N) → ι j) ℂ) (j : Fin N) : Matrix (ι j) (ι j) ℂ :=
  Matrix.of fun a a' => ∑ x ∈ Finset.univ.filter (fun x : (k : Fin N) → ι k => x j = a),
    ρ x (Function.update x j a')

/-- The `N`-fold tensor product `σ₁ ⊗ ⋯ ⊗ σ_N`, `(⊗ σ)(x, y) = Π_j σ_j(x j, y j)`. -/
def prodState {N : ℕ} {ι : Fin N → Type*} (σ : (j : Fin N) → Matrix (ι j) (ι j) ℂ) :
    Matrix ((j : Fin N) → ι j) ((j : Fin N) → ι j) ℂ :=
  Matrix.of fun x y => ∏ j, σ j (x j) (y j)

/-! ### Sanity checks -/

/-- `Tr₂ (A ⊗ B) = (Tr B) A`. -/
example {ι κ : Type*} [Fintype κ] (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) :
    ptrace2 (Matrix.kronecker A B) = B.trace • A := by
  ext i i'
  simp [ptrace2, Matrix.kronecker, Matrix.trace, Finset.mul_sum, mul_comm]

/-- `Tr₁ (A ⊗ B) = (Tr A) B`. -/
example {ι κ : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) :
    ptrace1 (Matrix.kronecker A B) = A.trace • B := by
  ext k k'
  simp [ptrace1, Matrix.kronecker, Matrix.trace, Finset.sum_mul]

end QEntropyRemainder


