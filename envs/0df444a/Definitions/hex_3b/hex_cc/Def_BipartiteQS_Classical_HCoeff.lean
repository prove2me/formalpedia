-- Prove2me | Definitions.hex_3b.hex_cc.Def_BipartiteQS_Classical_HCoeff
-- name    : BipartiteQS_Classical_HCoeff
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T13:00:22.976779+00:00
-- url     : https://prove2.me/theorems/3bcc0315-0b78-5200-a4d6-aa3afe625810
-- title:
--   Sorted forms, marginals, the coefficients h^λ_{µν} of S_µ ∗ S_ν = Σ_λ h^λ_{µν} S_λ, coset counts |S_k|/|S_{λ₁}×S_{λ₂}×⋯|, joint distributions
-- statement:
--   Partitions are nonincreasing, zero-padded vectors: $\mu\vdash(k,d)$ is a nonincreasing $\mu:$ `Fin d → ℕ` with $\sum_i\mu_i=k$, and a diagram over the pair alphabet is a nonincreasing $\lambda:$ `Fin (d*d) → ℕ` (at most $d^2$ rows).
--   - `IsRearrangement v a`: $v=a\circ\sigma$ for a bijection $\sigma$; `IsSortedForm v a`: $a$ is nonincreasing and a rearrangement of $v$ (frequencies identified with partitions, (2.49)).
--   - `rowMarginal f`, `colMarginal f`: $i\mapsto\sum_j f(i,j)$ and $j\mapsto\sum_i f(i,j)$.
--   - `hCoeff lam μ ν` is $h^\lambda_{\mu\nu}$ (p. 59): with $k=\sum_i\mu_i$, the number of distinct frequencies $F$ over $\mathcal A\times\mathcal A$ of strings in $\mathcal S_\mu*\mathcal S_\nu$ that are rearrangements of $\lambda$ ("the number of different product alphabets that lead to the same diagram $\lambda$"), so that $\mathcal S_\mu*\mathcal S_\nu=\sum_\lambda h^\lambda_{\mu\nu}\mathcal S_\lambda$. For example $h^{(3,2,1)}_{(3,3),(4,2)}=2$ and $h^{(2,2,1,1)}_{(3,3),(4,2)}=1$ (Example 2.1).
--   - `partitionsOf k n`: the partitions of $k$ with at most $n$ rows.
--   - `cosetCount k lam` is $|G|/|G_\lambda|$ with $G=S_k$ and $G_\lambda=S_{\lambda_1}\times S_{\lambda_2}\times\cdots$ (product over the rows of $\lambda$), as a rational number.
--   - `IsJointPMF p`: $p$ on $\mathcal A\times\mathcal A$ is nonnegative with total mass $1$, the joint distribution of a pair $X_1X_2$; `IsDistributionTriple p μ ν lam`: $\mu,\nu,\lambda$ are the sorted distributions of $X_1$, $X_2$ and $X_1X_2$.
--
--   **Formalization Note** A pair of random variables is represented by its joint probability mass function on $\mathcal A\times\mathcal A$; every statement in this chapter depends on the pair only through it.
-- source:
--   Christandl, The Structure of Bipartite Quantum States (2006), arXiv:quant-ph/0604183v1, §2.3.3, (2.49), p. 58; definition of h^λ_{µν}, p. 59; Corollary 2.22, p. 59; Theorem 2.24, p. 60

import Definitions.hex_af.hex_ca.Def_BipartiteQS_Classical_Strings

/-!
Christandl, *The Structure of Bipartite Quantum States* (PhD thesis, 2006),
arXiv:quant-ph/0604183v1, §2.3.3, pp. 58–60: frequencies identified with partitions (2.49),
the classical coefficients `h^λ_{μν}` of `S_μ ∗ S_ν = Σ_λ h^λ_{μν} S_λ` (p. 59), the coset
counts `|G|/|G_λ|` with `G = S_k` and `G_λ = S_{λ₁} × S_{λ₂} × ⋯` (Corollary 2.22), joint
distributions of a pair `X₁X₂` and their sorted triples `(µ̄, ν̄, λ̄)` (Theorem 2.24).

**Formalization Note** A partition `μ ⊢ (k, d)` (at most `d` rows) is a nonincreasing vector
`μ : Fin d → ℕ` with `Σ μ = k`, padded with zero rows; a partition with at most `d²` rows (a
diagram of a frequency over the pair alphabet `A × A`) is a nonincreasing `λ : Fin (d*d) → ℕ`.
The sorted form of a vector `v` is a nonincreasing `a : Fin n → α` with `v = a ∘ σ` for a
bijection `σ`. Row-wise addition of partitions is pointwise addition of the padded vectors.
A pair of random variables `X₁X₂` on `A × A` is given by its joint probability mass function
`p : Fin d × Fin d → ℝ` (nonnegative, summing to `1`); its marginals are the row and column
sums.
-/

set_option autoImplicit false

noncomputable section

namespace BipartiteQS.Classical

/-- `v` is a rearrangement of `a`: `v = a ∘ σ` for some bijection `σ` of the index sets. -/
def IsRearrangement {ι κ α : Type} (v : ι → α) (a : κ → α) : Prop :=
  ∃ σ : ι ≃ κ, ∀ i, v i = a (σ i)

/-- `a` is the sorted form of `v`: `a` is nonincreasing and a rearrangement of `v`
(frequencies are identified with partitions, (2.49), p. 58). -/
def IsSortedForm {ι α : Type} [Preorder α] {n : ℕ} (v : ι → α) (a : Fin n → α) : Prop :=
  Antitone a ∧ IsRearrangement v a

/-- The first marginal of a function on the pair alphabet: `i ↦ Σ_j f (i, j)`. -/
def rowMarginal {d : ℕ} {α : Type} [AddCommMonoid α] (f : Fin d × Fin d → α) : Fin d → α :=
  fun i => ∑ j, f (i, j)

/-- The second marginal of a function on the pair alphabet: `j ↦ Σ_i f (i, j)`. -/
def colMarginal {d : ℕ} {α : Type} [AddCommMonoid α] (f : Fin d × Fin d → α) : Fin d → α :=
  fun j => ∑ i, f (i, j)

open _root_.Classical in
/-- The classical coefficient `h^λ_{μν}` (p. 59): with `k = Σ μ`, the number of different
frequencies `F` over the pair alphabet `A × A` (the "product alphabets") of strings in
`S_μ ∗ S_ν` whose diagram is `λ`, i.e. `F` is a rearrangement of `λ`. Thus
`S_μ ∗ S_ν = Σ_λ h^λ_{μν} S_λ`. -/
def hCoeff {d : ℕ} (lam : Fin (d * d) → ℕ) (μ ν : Fin d → ℕ) : ℕ :=
  (((stringProduct (typeClass (∑ i, μ i) μ) (typeClass (∑ i, μ i) ν)).image freq).filter
    fun F => IsRearrangement F lam).card

open _root_.Classical in
/-- The partitions of `k` with at most `n` rows, as nonincreasing vectors `Fin n → ℕ`
(zero padded) with sum `k`. -/
def partitionsOf (k n : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n => Finset.range (k + 1)).filter
    fun lam => Antitone lam ∧ ∑ l, lam l = k

/-- The coset count `|G|/|G_λ|` of Corollary 2.22, with `G = S_k` and
`G_λ = S_{λ₁} × S_{λ₂} × ⋯` the product of the symmetric groups on the rows of `λ`. -/
def cosetCount {n : ℕ} (k : ℕ) (lam : Fin n → ℕ) : ℚ :=
  (Fintype.card (Equiv.Perm (Fin k)) : ℚ) / (Fintype.card ((l : Fin n) → Equiv.Perm (Fin (lam l))) : ℚ)

/-- `p` is the joint probability mass function of a pair of random variables `X₁X₂` with
values in `A × A`: nonnegative with total mass `1`. -/
def IsJointPMF {d : ℕ} (p : Fin d × Fin d → ℝ) : Prop :=
  (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1

/-- `(µ̄, ν̄, λ̄)` are the (sorted) distributions of `X₁`, `X₂` and of the pair `X₁X₂` with joint
probability mass function `p` (Theorem 2.24, p. 60). -/
def IsDistributionTriple {d : ℕ} (p : Fin d × Fin d → ℝ) (μ ν : Fin d → ℝ)
    (lam : Fin (d * d) → ℝ) : Prop :=
  IsSortedForm (rowMarginal p) μ ∧ IsSortedForm (colMarginal p) ν ∧ IsSortedForm p lam

end BipartiteQS.Classical


