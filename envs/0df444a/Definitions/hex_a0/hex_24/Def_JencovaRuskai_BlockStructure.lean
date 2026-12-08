-- Prove2me | Definitions.hex_a0.hex_24.Def_JencovaRuskai_BlockStructure
-- name    : JencovaRuskai_BlockStructure
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:07:20.065019+00:00
-- url     : https://prove2.me/theorems/a0247b3f-16d0-5f7e-b8e9-c569a31b3988
-- title:
--   Block decompositions $\mathcal H_2=\bigoplus_\nu\mathcal H^L_\nu\otimes\mathcal H^R_\nu$ of Theorem 12 and Corollary 13
-- statement:
--   A decomposition $\mathcal H_2=\bigoplus_\nu\mathcal H^L_\nu\otimes\mathcal H^R_\nu$ is a finite family of dimensions $l_\nu,r_\nu$ and a unitary $W$ from $\mathcal H_2$ onto $\bigoplus_\nu\mathbb C^{l_\nu}\otimes\mathbb C^{r_\nu}$.
--
--   * $\oplus_\nu A^L_\nu\otimes A^R_\nu$ on $\mathcal H_1\otimes\bigoplus_\nu\mathcal H^L_\nu\otimes\mathcal H^R_\nu$ with $A^L_\nu$ on $\mathcal H_1\otimes\mathcal H^L_\nu$, $A^R_\nu$ on $\mathcal H^R_\nu$; and on $\mathcal H_1\otimes(\bigoplus_\nu\mathcal H^L_\nu\otimes\mathcal H^R_\nu)\otimes\mathcal H_3$ with $A^R_\nu$ on $\mathcal H^R_\nu\otimes\mathcal H_3$.
--   * **Theorem 12 structure** of a pair $(A_{12},B_{12})$: there are such a decomposition and positive semidefinite $A^L_\nu=B^L_\nu$ on $\mathcal H_1\otimes\mathcal H^L_\nu$, $A^R_\nu,B^R_\nu$ on $\mathcal H^R_\nu$ with $(I_1\otimes W)A_{12}(I_1\otimes W)^*=\oplus_\nu A^L_\nu\otimes A^R_\nu$ and $(I_1\otimes W)B_{12}(I_1\otimes W)^*=\oplus_\nu A^L_\nu\otimes B^R_\nu$ (conditions (i)-(iv)).
--   * **Corollary 13 (Hayden-Jozsa-Petz-Winter) structure** of $A_{123}$: such a decomposition of $\mathcal H_2$ and positive semidefinite $A^L_\nu$ on $\mathcal H_1\otimes\mathcal H^L_\nu$, $A^R_\nu$ on $\mathcal H^R_\nu\otimes\mathcal H_3$ with $(I_1\otimes W\otimes I_3)A_{123}(I_1\otimes W\otimes I_3)^*=\oplus_\nu A^L_\nu\otimes A^R_\nu$.
--
--   **Formalization Note** Summands of dimension $0$ are allowed; they contribute nothing and can be dropped, so the class of matrices with the structure is the paper's.
-- source:
--   Jenčová, Ruskai, A Unified Treatment of Convexity of Relative Entropy and Related Trace Functions, with Conditions for Equality, arXiv:0903.2895v4, Theorem 12 and Corollary 13, p. 15

import Mathlib

set_option autoImplicit false

/-!
# Block decompositions `H_2 = ⊕_ν H^L_ν ⊗ H^R_ν` (Theorem 12, Corollary 13)

Jenčová and Ruskai, arXiv:0903.2895v4, Theorem 12 and Corollary 13 (p. 15).

A decomposition `H_2 = ⊕_ν H^L_ν ⊗ H^R_ν` is taken up to a unitary identification: a finite
family of dimensions `l ν, r ν` (`ν ∈ Fin N`) and a unitary `W` from `H_2 = ℂ^n` onto
`⊕_ν ℂ^{l ν} ⊗ ℂ^{r ν}` (indexed by the sigma type `DSum l r`). Zero-dimensional summands are
allowed; they contribute nothing and can be dropped, so this does not change which matrices
have the structure.
-/

noncomputable section

namespace JencovaRuskai

open Matrix
open scoped ComplexOrder
open scoped Kronecker

/-- The index type of `⊕_{ν < N} ℂ^{l ν} ⊗ ℂ^{r ν}`. -/
abbrev DSum {N : ℕ} (l r : Fin N → ℕ) : Type := Σ i : Fin N, Fin (l i) × Fin (r i)

variable {m n k : Type} [Fintype m] [Fintype n] [Fintype k]
  [DecidableEq m] [DecidableEq n] [DecidableEq k]

/-- `⊕_ν A^L_ν ⊗ A^R_ν` on `H_1 ⊗ (⊕_ν H^L_ν ⊗ H^R_ν)` with `A^L_ν` on `H_1 ⊗ H^L_ν` and
`A^R_ν` on `H^R_ν` (Theorem 12 (ii)-(iii)). -/
def blockTensor2 {N : ℕ} (l r : Fin N → ℕ)
    (AL : ∀ i, Matrix (m × Fin (l i)) (m × Fin (l i)) ℂ)
    (AR : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℂ) :
    Matrix (m × DSum l r) (m × DSum l r) ℂ :=
  fun a b =>
    if h : a.2.1 = b.2.1 then
      AL a.2.1 (a.1, a.2.2.1) (b.1, Fin.cast (congrArg l h).symm b.2.2.1) *
        AR a.2.1 a.2.2.2 (Fin.cast (congrArg r h).symm b.2.2.2)
    else 0

/-- `⊕_ν A^L_ν ⊗ A^R_ν` on `H_1 ⊗ (⊕_ν H^L_ν ⊗ H^R_ν) ⊗ H_3` with `A^L_ν` on `H_1 ⊗ H^L_ν`
and `A^R_ν` on `H^R_ν ⊗ H_3` (Corollary 13 (ii)). -/
def blockTensor3 {N : ℕ} (l r : Fin N → ℕ)
    (AL : ∀ i, Matrix (m × Fin (l i)) (m × Fin (l i)) ℂ)
    (AR : ∀ i, Matrix (Fin (r i) × k) (Fin (r i) × k) ℂ) :
    Matrix (m × (DSum l r × k)) (m × (DSum l r × k)) ℂ :=
  fun a b =>
    if h : a.2.1.1 = b.2.1.1 then
      AL a.2.1.1 (a.1, a.2.1.2.1) (b.1, Fin.cast (congrArg l h).symm b.2.1.2.1) *
        AR a.2.1.1 (a.2.1.2.2, a.2.2) (Fin.cast (congrArg r h).symm b.2.1.2.2, b.2.2)
    else 0

/-- Theorem 12 (i)-(iv), p. 15: `H_2 = ⊕_ν H^L_ν ⊗ H^R_ν` (up to the unitary `W`),
`A_12 = ⊕_ν A^L_ν ⊗ A^R_ν`, `B_12 = ⊕_ν B^L_ν ⊗ B^R_ν` with `A^L_ν = B^L_ν ∈ B(H_1 ⊗ H^L_ν)⁺`
and `A^R_ν, B^R_ν ∈ B(H^R_ν)⁺`. -/
def IsMPTBlockPair (A B : Matrix (m × n) (m × n) ℂ) : Prop :=
  ∃ (N : ℕ) (l r : Fin N → ℕ) (W : Matrix (DSum l r) n ℂ),
    W * Wᴴ = 1 ∧ Wᴴ * W = 1 ∧
    ∃ (AL : ∀ i, Matrix (m × Fin (l i)) (m × Fin (l i)) ℂ)
      (AR BR : ∀ i, Matrix (Fin (r i)) (Fin (r i)) ℂ),
      (∀ i, (AL i).PosSemidef) ∧ (∀ i, (AR i).PosSemidef) ∧ (∀ i, (BR i).PosSemidef) ∧
      ((1 : Matrix m m ℂ) ⊗ₖ W) * A * ((1 : Matrix m m ℂ) ⊗ₖ W)ᴴ = blockTensor2 l r AL AR ∧
      ((1 : Matrix m m ℂ) ⊗ₖ W) * B * ((1 : Matrix m m ℂ) ⊗ₖ W)ᴴ = blockTensor2 l r AL BR

/-- Corollary 13 (i)-(ii), p. 15 (the Hayden-Jozsa-Petz-Winter structure): `H_2 = ⊕_ν H^L_ν ⊗
H^R_ν` (up to the unitary `W`) and `A_123 = ⊕_ν A^L_ν ⊗ A^R_ν` with `A^L_ν ∈ B(H_1 ⊗ H^L_ν)⁺`,
`A^R_ν ∈ B(H^R_ν ⊗ H_3)⁺`. -/
def IsMarkovBlock (A : Matrix (m × (n × k)) (m × (n × k)) ℂ) : Prop :=
  ∃ (N : ℕ) (l r : Fin N → ℕ) (W : Matrix (DSum l r) n ℂ),
    W * Wᴴ = 1 ∧ Wᴴ * W = 1 ∧
    ∃ (AL : ∀ i, Matrix (m × Fin (l i)) (m × Fin (l i)) ℂ)
      (AR : ∀ i, Matrix (Fin (r i) × k) (Fin (r i) × k) ℂ),
      (∀ i, (AL i).PosSemidef) ∧ (∀ i, (AR i).PosSemidef) ∧
      ((1 : Matrix m m ℂ) ⊗ₖ (W ⊗ₖ (1 : Matrix k k ℂ))) * A *
          ((1 : Matrix m m ℂ) ⊗ₖ (W ⊗ₖ (1 : Matrix k k ℂ)))ᴴ = blockTensor3 l r AL AR

end JencovaRuskai


