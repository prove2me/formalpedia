-- Prove2me | Definitions.hex_70.hex_0b.Def_RandRegSparse_Flexibility
-- name    : RandRegSparse_Flexibility
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T22:32:47.671246+00:00
-- url     : https://prove2.me/theorems/700b14de-314d-5a35-9378-16f58b9b8638
-- title:
--   Process flexibility: the LP $z(G,D)$, the loss $L(G,D)$, $L_{\mathcal D}(G)$ and the class $\mathcal B(p)$
-- statement:
--   There are $n$ supply nodes of capacity $1$ and $n$ demand nodes, both indexed by $\mathrm{Fin}\,n$. A process flexibility network is a bipartite graph, given by its edge relation $E$ ($E(i,j)$: supply $i$ can serve demand $j$).
--
--   1. **Fulfilled demand** (2.1): $z(G,D)=\max\sum_{(i,j)\in E}x_{ij}$ over $x_{ij}\ge0$ supported on $E$ with $\sum_j x_{ij}\le1$ for every supply $i$ and $\sum_i x_{ij}\le D_j$ for every demand $j$.
--   2. **Loss**: $L(G,D)=z(K_{n,n},D)-z(G,D)$, where $K_{n,n}$ is the complete relation; **expected loss** $L_{\mathcal D}(G)=\mathbb E_{D\sim\mathcal D}[L(G,D)]$.
--   3. **$\mathcal B(p)$** (Definition 3.3): the probability distributions on $\mathbb R^n$ under which every coordinate $D_i$ is supported on $[0,1/p]$; coordinates may be dependent and non-identically distributed.
--   4. **Scaled Bernoulli realization**: for an active set $S$, $D=\mathbf 1_S/p$ ($D_j=1/p$ on $S$, $0$ elsewhere). Under $\mathcal D_p$ the active set keeps each node independently with probability $p$.
--
--   **Formalization Note** $z$ is the supremum of the LP values; for $D\ge0$ the feasible set is nonempty and compact and the objective is at most $n$, so it is the maximum of (2.1). For a $D$ with a negative coordinate the LP is infeasible and the value is $\sup\emptyset=0$ in Lean; every statement uses $D\ge0$. Multi-edges do not change (2.1), so a multigraph enters through its support. $L_{\mathcal D}(G)$ is the Bochner integral of a bounded continuous integrand.
-- source:
--   Li, Niu, Wei and Xu, Optimality of Random Regular Graphs in Sparse Network Designs, arXiv:2606.14995v2, Section 2, eq. (2.1), p. 4; Definition 3.3, p. 10; Section 2.1, p. 5

import Mathlib

/-!
# Process flexibility: the LP `z(G, D)`, the loss `L(G, D)`, `L_D(G)` and the class `B(p)`

Li, Niu, Wei and Xu, *Optimality of Random Regular Graphs in Sparse Network Designs*,
arXiv:2606.14995v2, Section 2 (eq. (2.1), p. 4) and Definition 3.3 (p. 10).

**Formalization Note.**
* Supply nodes and demand nodes are both `Fin n` (paper node `i` is index `i − 1`). A process
  flexibility network is its edge relation `E : Fin n → Fin n → Prop`, `E i j` meaning supply `i`
  can serve demand `j`. Multi-edges do not change the LP (2.1), so a multigraph enters through the
  support of its edge multiset; `K_{n,n}` is the relation `fun _ _ => True`.
* `fulfilled E D` is the LP value (2.1): the supremum of `∑ x_ij` over flows `x ≥ 0` supported on
  `E` with supply rows `∑_j x_ij ≤ 1` and demand columns `∑_i x_ij ≤ D_j`. For `D ≥ 0` the feasible
  set is nonempty (`x = 0`) and compact and the objective is at most `n`, so the supremum is the
  maximum of (2.1). For a `D` with a negative coordinate the LP is infeasible and the value is
  `sSup ∅ = 0`; every statement of the mission uses `D ≥ 0`.
* `expectedFlexLoss E μ = ∫ L(E, D) dμ(D)` is `L_D(G)`. For `μ ∈ B(p)` the integrand is bounded
  (`0 ≤ L ≤ n` for `D ≥ 0`) and continuous in `D`, so the Bochner integral is the expectation.
* `B(p)` (Definition 3.3): probability measures on `ℝⁿ` (`Fin n → ℝ`, product Borel σ-algebra)
  under which every coordinate lies in `[0, 1/p]` almost surely, i.e. is supported on `[0, 1/p]`;
  coordinates may be dependent and non-identically distributed.
* `bernoulliDemand p S` is the realization `D = 1_S / p` of the scaled Bernoulli demand `D_p`
  (p. 5): `D_j = 1/p` on the active set `S = supp(D)` and `0` elsewhere. Under `D_p` the active
  set is a random subset in which each node is kept independently with probability `p`; the
  expectation over it is the published `SparseMatchingDesign.expectation n p`.
-/

namespace RandRegSparse

open MeasureTheory

/-- A feasible flow of the LP (2.1) on the network `E` for the demand realization `D`. -/
def IsFeasibleFlow {n : ℕ} (E : Fin n → Fin n → Prop) (D : Fin n → ℝ)
    (x : Fin n → Fin n → ℝ) : Prop :=
  (∀ i j, 0 ≤ x i j) ∧ (∀ i j, ¬ E i j → x i j = 0) ∧
    (∀ i, ∑ j, x i j ≤ 1) ∧ (∀ j, ∑ i, x i j ≤ D j)

/-- The maximum total fulfilled demand `z(G, D)` of (2.1). -/
noncomputable def fulfilled {n : ℕ} (E : Fin n → Fin n → Prop) (D : Fin n → ℝ) : ℝ :=
  sSup {v : ℝ | ∃ x : Fin n → Fin n → ℝ, IsFeasibleFlow E D x ∧ v = ∑ i, ∑ j, x i j}

/-- The realized loss `L(G, D) = z(K_{n,n}, D) − z(G, D)` (p. 4). -/
noncomputable def flexLoss {n : ℕ} (E : Fin n → Fin n → Prop) (D : Fin n → ℝ) : ℝ :=
  fulfilled (fun _ _ => True) D - fulfilled E D

/-- The expected loss `L_D(G) = E_{D∼D}[L(G, D)]` (p. 4). -/
noncomputable def expectedFlexLoss {n : ℕ} (E : Fin n → Fin n → Prop)
    (μ : Measure (Fin n → ℝ)) : ℝ :=
  ∫ D, flexLoss E D ∂μ

/-- `μ ∈ B(p)`: a `(1/p)`-bounded demand distribution (Definition 3.3, p. 10). -/
def IsBoundedDemand {n : ℕ} (p : ℝ) (μ : Measure (Fin n → ℝ)) : Prop :=
  IsProbabilityMeasure μ ∧ ∀ i : Fin n, ∀ᵐ D ∂μ, D i ∈ Set.Icc (0 : ℝ) (1 / p)

/-- The scaled Bernoulli demand realization with active set `S`: `D_j = 1/p` for `j ∈ S`, else `0`. -/
noncomputable def bernoulliDemand {n : ℕ} (p : ℝ) (S : Finset (Fin n)) : Fin n → ℝ :=
  fun j => if j ∈ S then 1 / p else 0

end RandRegSparse


