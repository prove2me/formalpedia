-- Prove2me | Definitions.hex_2a.hex_7a.Def_BudgetWelfare_Weighted
-- name    : BudgetWelfare_Weighted
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:19:39.229192+00:00
-- url     : https://prove2.me/theorems/2a7a6e1a-fb2a-56e2-861c-ab6090c59ef9
-- title:
--   Weighted profiles, the duplicated profile $\mathcal P(P,\omega)$ and weighted moving-phantom mechanisms $B^F$
-- statement:
--   Voter $i$ has a weight $\omega_i \in \mathbb N$; $b = \sum_i \omega_i$. $\mathcal P(P,\omega)$ is the unweighted profile with $b$ voters in which voter $i$ is duplicated $\omega_i$ times. For a family of phantom systems $F$, the **weighted moving-phantom mechanism** $B^F$ uses $F_b$ and, on alternative $j$, the $n+1$ phantoms $f_{\Omega_{0,j}},\dots,f_{\Omega_{n,j}}$, where $\Omega_{i,j}$ is the total weight of the voters with the first to $i$-th lowest votes on $j$ (ties broken arbitrarily, $\Omega_{0,j} = 0$); it returns the medians of these phantoms and the $n$ votes at a time of normalization.
--
--   **Formalization Note** The tie-breaking is an order $\sigma_j$ of the voters by nondecreasing vote on each $j$ (`IsVoteOrder`); results quantify over every such order. Outputs are described relationally (`IsWeightedMPOutput`). In $\mathcal P(P,\omega)$ the copies are listed voter by voter.
-- source:
--   Cembrano, Freeman, Schmidt-Kraepelin, Utke, Social Welfare in Budget Aggregation, arXiv:2602.23027v2, Appendix B.5, pp. 41–42 (PDF pp. 42–43)

import Mathlib
import Definitions.hex_2c.hex_95.Def_BudgetWelfare_MovingPhantom

namespace BudgetWelfare

/-- The voters of the duplicated profile, in order: voter `i` repeated `ω_i` times. -/
def dupVoterList {n : ℕ} (ω : Fin n → ℕ) : List (Fin n) :=
  (List.finRange n).flatMap (fun i => List.replicate (ω i) i)

theorem dupVoterList_length {n : ℕ} (ω : Fin n → ℕ) : (dupVoterList ω).length = ∑ i, ω i := by
  simp [dupVoterList, List.length_flatMap, Fin.sum_univ_def]

/-- The voter of the weighted profile that the `r`-th voter of `P(P, ω)` duplicates. -/
def dupIndex {n : ℕ} (ω : Fin n → ℕ) (r : Fin (∑ i, ω i)) : Fin n :=
  (dupVoterList ω).get (Fin.cast (dupVoterList_length ω).symm r)

/-- `P(P, ω)` (Appendix B.5, pp. 41–42, PDF pp. 42–43): the unweighted profile with
`b = Σ_{i ∈ [n]} ω_i` voters obtained from the weighted profile `(P, ω)` by duplicating each
voter `i` exactly `ω_i` times.

**Formalization Note** The copies are listed voter by voter (`ω_1` copies of voter 1, then `ω_2`
copies of voter 2, …); the paper does not fix an order, and moving-phantom mechanisms are
anonymous. -/
def dupProfile {n m : ℕ} (P : Profile n m) (ω : Fin n → ℕ) : Profile (∑ i, ω i) m :=
  fun r => P (dupIndex ω r)

/-- `σ` lists, for every alternative `j`, the voters in nondecreasing order of their votes on `j`
(`σ j r` is the voter with the `(r+1)`-th lowest vote, ties broken arbitrarily). -/
def IsVoteOrder {n m : ℕ} (P : Profile n m) (σ : Fin m → Equiv.Perm (Fin n)) : Prop :=
  ∀ j (r r' : Fin n), r ≤ r' → vote P (σ j r) j ≤ vote P (σ j r') j

/-- `Ω_{i,j}` (Appendix B.5, p. 42, PDF p. 43): the total weight of the voters with the first to
`i`-th lowest votes on `j` (`Ω_{0,j} = 0`), for the tie-breaking order `σ`. -/
def cumWeight {n m : ℕ} (ω : Fin n → ℕ) (σ : Fin m → Equiv.Perm (Fin n)) (i : ℕ) (j : Fin m) :
    ℕ :=
  ∑ r : Fin n, if (r : ℕ) < i then ω (σ j r) else 0

/-- The weighted median `med(f_{Ω_{0,j}}(t), …, f_{Ω_{n,j}}(t), p_{1,j}, …, p_{n,j})` on `j` at
time `t`, with `f = F_b` the phantom system of the total weight `b = Σ ω_i` (Appendix B.5,
p. 42, PDF p. 43). -/
noncomputable def weightedPhantomMedian {n m : ℕ} (F : ℕ → ℕ → ℝ → ℝ) (P : Profile n m)
    (ω : Fin n → ℕ) (σ : Fin m → Equiv.Perm (Fin n)) (t : ℝ) (j : Fin m) : ℝ :=
  med ((List.range (n + 1)).map (fun i => F (∑ i', ω i') (cumWeight ω σ i j) t) ++
    List.ofFn (fun i => vote P i j))

/-- `a` is an **output of the weighted moving-phantom mechanism `B^F`** on the weighted profile
`(P, ω)` with tie-breaking `σ` (Appendix B.5, p. 42, PDF p. 43): for some `t⋆ ∈ [0,1]` the
weighted medians sum to `1` and `a_j` is the weighted median on `j` at `t⋆`. -/
def IsWeightedMPOutput {n m : ℕ} (F : ℕ → ℕ → ℝ → ℝ) (P : Profile n m) (ω : Fin n → ℕ)
    (σ : Fin m → Equiv.Perm (Fin n)) (a : Fin m → ℝ) : Prop :=
  ∃ t ∈ Set.Icc (0 : ℝ) 1, ∑ j, weightedPhantomMedian F P ω σ t j = 1 ∧
    a = fun j => weightedPhantomMedian F P ω σ t j

end BudgetWelfare


