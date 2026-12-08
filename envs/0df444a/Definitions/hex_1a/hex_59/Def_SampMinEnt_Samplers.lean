-- Prove2me | Definitions.hex_1a.hex_59.Def_SampMinEnt_Samplers
-- name    : SampMinEnt_Samplers
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:05:23.819071+00:00
-- url     : https://prove2.me/theorems/1a5955fe-2144-5f5e-b1d2-63feff37a888
-- title:
--   Distributions on finite sets, $(n,\xi,\varepsilon)$-samplers and $(M,n,\xi,\delta,\varepsilon)$- and $(n,\xi,\delta,\varepsilon)$-parallel samplers
-- statement:
--   A distribution on a finite set is a nonnegative real function with total mass $1$; $\Pr_{x\sim p}[A]=\sum_{x\in A}p(x)$.
--
--   - A distribution $P_S$ over subsets $S\subseteq[n]$ supported on subsets of one size $r$ (Definition 2.1: "we will assume that $P_S$ is completely supported on subsets of the same size").
--   - **$(n,\xi,\varepsilon)$-sampler** (Definition 2.1): $\Pr_S\big[\tfrac1{|S|}\sum_{i\in S}\beta_i\le\tfrac1n\sum_{i=1}^n\beta_i-\xi\big]\le\varepsilon$ for every $\beta\in[0,1]^n$ (one-sided).
--   - $B(\beta,S,\xi)\subseteq[M]$ for $\beta\in[0,1]^{M\times n}$: the $\alpha$ with $\tfrac1{|S|}\sum_{i\in S}\beta^\alpha_i\le\tfrac1n\sum_i\beta^\alpha_i-\xi$.
--   - **$(M,n,\xi,\delta,\varepsilon)$-parallel sampler** (Definition 6.14): for every distribution $\omega$ on $[M]$ and every $\beta\in[0,1]^{M\times n}$, $\Pr_S[\omega(B(\beta,S,\xi))\ge\delta]\le\varepsilon$; an **$(n,\xi,\delta,\varepsilon)$-parallel sampler** is one for every $M\in\mathbb N$.
--
--   **Formalization Note** $[n]$ is `Fin n`; the subset size $r$ is an explicit parameter of each predicate. The predicates are defined for every real $\xi$; the theorems assume $\xi\in[0,1]$ as in Definition 6.14. $1/|S|$ and $1/n$ are real divisions; at $|S|=0$ or $n=0$ Lean gives $0$, which only matters for $P_S$-null subsets (the support has size $r\ge1$ wherever it is used).
-- source:
--   R. König, R. Renner, Sampling of min-entropy relative to quantum knowledge, arXiv:0712.4291v1, Definition 2.1, p. 6; Definition 6.14, p. 37

import Mathlib

/-!
König, Renner, arXiv:0712.4291v1, Definition 2.1, p. 6: "An (n, ξ, ε)-sampler is a probability
distribution P_S over subsets S ⊂ [n] with the property that
Pr_S[(1/|S|) Σ_{i∈S} β_i ≤ (1/n) Σ_{i=1}^n β_i − ξ] ≤ ε for all (β_1, …, β_n) ∈ [0,1]^n. (4)
For simplicity, we will assume that P_S is completely supported on subsets of the same size";
Definition 6.14, p. 37: "Let M, n ∈ ℕ. For any subset S ⊂ [n], matrix
β = (β^α_i)_{α∈[M], i∈[n]} ∈ [0,1]^{M×n} and ξ ∈ [0,1], let B(β, S, ξ) ⊂ [M] be the set of α ∈ [M]
such that (1/|S|) Σ_{i∈S} β^α_i ≤ (1/n) Σ_{i=1}^n β^α_i − ξ. A (M, n, ξ, δ, ε)-parallel sampler is a
distribution P_S over subsets S of [n] with the property that for every fixed probability
distribution ω on [M], Pr_S[ω(B(β, S, ξ)) ≥ δ] ≤ ε for all β ∈ [0,1]^{M×n}. A (n, ξ, δ, ε)-parallel
sampler is a (M, n, ξ, δ, ε)-parallel sampler for any M ∈ ℕ."

`[n]` is `Fin n`, a subset is a `Finset (Fin n)`, and a distribution on a finite set is a
nonnegative real function summing to one. The common subset size `|S| = r` is a parameter.
-/

namespace SampMinEnt

/-- A probability distribution on a finite set. -/
def IsProbDist {α : Type} [Fintype α] (p : α → ℝ) : Prop := (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

open Classical in
/-- The probability `Pr_{x∼p}[A(x)]` of an event under a distribution `p` on a finite set. -/
noncomputable def prob {α : Type} [Fintype α] (p : α → ℝ) (A : α → Prop) : ℝ :=
  ∑ x, if A x then p x else 0

/-- A distribution `P_S` over subsets of `[n]` completely supported on subsets of size `r`. -/
def IsFixedSizeDist (n r : ℕ) (P : Finset (Fin n) → ℝ) : Prop :=
  IsProbDist P ∧ ∀ s, P s ≠ 0 → s.card = r

/-- The average `(1/|S|) Σ_{i∈S} β_i` of the values indexed by `S`. -/
noncomputable def subsetAvg {n : ℕ} (β : Fin n → ℝ) (s : Finset (Fin n)) : ℝ :=
  (∑ i ∈ s, β i) / s.card

/-- The full average `(1/n) Σ_{i=1}^n β_i`. -/
noncomputable def fullAvg {n : ℕ} (β : Fin n → ℝ) : ℝ := (∑ i, β i) / n

/-- An `(n, ξ, ε)`-sampler (Definition 2.1) supported on subsets of size `r`: for every
`β ∈ [0,1]^n`, `Pr_S[(1/|S|) Σ_{i∈S} β_i ≤ (1/n) Σ_i β_i − ξ] ≤ ε` (one-sided). -/
def IsSampler (n r : ℕ) (ξ ε : ℝ) (P : Finset (Fin n) → ℝ) : Prop :=
  IsFixedSizeDist n r P ∧
    ∀ β : Fin n → ℝ, (∀ i, β i ∈ Set.Icc (0 : ℝ) 1) →
      prob P (fun s => subsetAvg β s ≤ fullAvg β - ξ) ≤ ε

open Classical in
/-- The bad set `B(β, S, ξ) ⊂ [M]` of Definition 6.14. -/
noncomputable def badSet {M n : ℕ} (β : Fin M → Fin n → ℝ) (s : Finset (Fin n)) (ξ : ℝ) :
    Finset (Fin M) :=
  Finset.univ.filter (fun α => subsetAvg (β α) s ≤ fullAvg (β α) - ξ)

/-- An `(M, n, ξ, δ, ε)`-parallel sampler (Definition 6.14) supported on subsets of size `r`:
for every distribution `ω` on `[M]` and every `β ∈ [0,1]^{M×n}`,
`Pr_S[ω(B(β, S, ξ)) ≥ δ] ≤ ε`. -/
def IsParallelSamplerM (M n r : ℕ) (ξ δ ε : ℝ) (P : Finset (Fin n) → ℝ) : Prop :=
  IsFixedSizeDist n r P ∧
    ∀ ω : Fin M → ℝ, IsProbDist ω →
      ∀ β : Fin M → Fin n → ℝ, (∀ α i, β α i ∈ Set.Icc (0 : ℝ) 1) →
        prob P (fun s => δ ≤ ∑ α ∈ badSet β s ξ, ω α) ≤ ε

/-- An `(n, ξ, δ, ε)`-parallel sampler: an `(M, n, ξ, δ, ε)`-parallel sampler for every
`M ∈ ℕ` (Definition 6.14). -/
def IsParallelSampler (n r : ℕ) (ξ δ ε : ℝ) (P : Finset (Fin n) → ℝ) : Prop :=
  ∀ M : ℕ, IsParallelSamplerM M n r ξ δ ε P

end SampMinEnt


