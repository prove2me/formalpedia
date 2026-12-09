-- Prove2me | Definitions.hex_b3.hex_b2.Def_FMS1_HProcess
-- name    : FMS1_HProcess
-- status  : Definition
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T00:48:37.110962+00:00
-- url     : https://prove2.me/theorems/b3b26b42-885c-5046-ad41-8c16cf14e271
-- title:
--   The $H$-bootstrap percolation process
-- statement:
--   Let $H$ be a fixed graph and let $G$ be a graph on a finite vertex set $V$. For a graph $F$ on $V$, write $n_H(F)$ for the number of copies of $H$ in $F$, that is, the number of subgraphs of $F$ isomorphic to $H$; for a pair $e \in \binom{V}{2}$, write $F + e$ for the graph with vertex set $V$ and edge set $E(F) \cup \{e\}$.
--
--   The **$H$-bootstrap percolation process** ($H$-process for short) with **starting graph** $G$ is the sequence $(G_i)_{i \ge 0}$ of graphs on the vertex set $V(G_i) := V$ defined by $G_0 := G$ and, for $i \ge 1$,
--
--   $$
--   E(G_i) := E(G_{i-1}) \cup \Big\{ e \in \tbinom{V}{2} \,:\, n_H(G_{i-1} + e) > n_H(G_{i-1}) \Big\}.
--   $$
--
--   In words, each step adds simultaneously every missing edge whose addition creates a new copy of $H$. Since the process only adds edges and $V$ is finite, it stabilises: $\tilde G = G_t = G_{t+1} = \cdots$ for some $t$. The graph $\tilde G$, equivalently the union $\bigcup_{i \ge 0} G_i$ of all graphs of the process, is the **final graph** of the process, and the process **percolates** if $\tilde G$ is the complete graph $K_n$ on $V$, where $n = |V|$.
--
--   This is the basic object of graph bootstrap percolation, introduced by Bollobás; the running time $\tau_H(G)$ and the maximum running time $M_H(n)$ are defined from it.
--
--   **Formalization Note** $H$ is a simple graph on an arbitrary vertex type $W$ and $G$ a simple graph on a finite type $V$. One step of the process is `FMS1.hStep H`, and $G_i$ is `FMS1.hProcess H G i`, the $i$-fold iterate of `hStep H` applied to $G$. The count $n_H$ is Mathlib's `SimpleGraph.copyCount` (unlabelled copies, i.e. subgraphs isomorphic to $H$); the paper does not say whether copies are labelled, and the process is the same either way since only the comparison $n_H(G_{i-1}+e) > n_H(G_{i-1})$ is used. $F + e$ is `F ⊔ fromEdgeSet {e}`; a loop or an existing edge never increases the count, so it is never added. The final graph `FMS1.finalGraph H G` is defined as the supremum $\bigsqcup_i G_i$ (that it equals $G_t$ for all large $t$ is a separate fact), and `FMS1.Percolates H G` means `finalGraph H G = ⊤`.
-- source:
--   D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3, https://arxiv.org/abs/2308.00498v3, Section 1 (Introduction), running text introducing the $H$-bootstrap percolation process: the displayed definition of $V(G_i)$, $E(G_i)$, the starting graph, the final graph $\tilde G$ and percolation (main.tex l.127–134); notation $G+e$ from Section 2 (l.197).

import Mathlib.Combinatorics.SimpleGraph.Copy

/-!
# The `H`-bootstrap percolation process

Source: main.tex l.127–134 (Section 1, running text), with the notation `G + e` of l.197.

For a fixed graph `H` (on an arbitrary vertex type `W`) and a starting graph `G` on a finite
vertex type `V`, the `H`-process is the sequence `G₀ := G`,
`E(Gᵢ) := E(Gᵢ₋₁) ∪ {e ∈ (V choose 2) : n_H(Gᵢ₋₁ + e) > n_H(Gᵢ₋₁)}`,
where `n_H` is the number of copies of `H` (Mathlib's `SimpleGraph.copyCount`, which counts
subgraphs isomorphic to `H`).
-/

namespace FMS1

open SimpleGraph

variable {V W : Type*} [Fintype V]

/-- The one-step operator of the `H`-bootstrap percolation process (main.tex l.130–132):
from a graph `G` it adds every pair `e` of vertices such that adding `e` to `G` strictly increases
the number of copies of `H`, `n_H(G + e) > n_H(G)`. Here `G + e` is `G ⊔ fromEdgeSet {e}`
(l.197: same vertex set, edge set `E(G) ∪ {e}`); `n_H` is `SimpleGraph.copyCount`
(unlabelled copies, i.e. subgraphs isomorphic to `H`). A loop `s(v, v)` or an existing edge `e`
never increases the count, so it is never added (and `fromEdgeSet` discards loops anyway). -/
noncomputable def hStep (H : SimpleGraph W) (G : SimpleGraph V) : SimpleGraph V :=
  G ⊔ fromEdgeSet {e : Sym2 V | (G ⊔ fromEdgeSet {e}).copyCount H > G.copyCount H}

/-- The `H`-bootstrap percolation process (`H`-process) on the starting graph `G`
(main.tex l.127–133): the sequence `(Gᵢ)_{i ≥ 0}` with `G₀ := G` and `Gᵢ := hStep H Gᵢ₋₁`
for `i ≥ 1`, i.e. `hProcess H G i` is the graph `Gᵢ` at time `i` (l.235). All `Gᵢ` live on the
vertex type `V` of `G` (`V(Gᵢ) := V(G)`). -/
noncomputable def hProcess (H : SimpleGraph W) (G : SimpleGraph V) (i : ℕ) : SimpleGraph V :=
  (hStep H)^[i] G

/-- The final graph `G̃` of the `H`-process on `G` (main.tex l.133–134): the graph at which the
process stabilises, `G̃ = G_t = G_{t+1} = ⋯`. Since the process only adds edges and `V` is finite,
the sequence is increasing and eventually constant, so its eventual value is its supremum; we
define `G̃` as `⨆ i, Gᵢ` (that this equals `G_t` for all large `t` is a separate lemma). -/
noncomputable def finalGraph (H : SimpleGraph W) (G : SimpleGraph V) : SimpleGraph V :=
  ⨆ i, hProcess H G i

/-- The `H`-process on `G` percolates (main.tex l.134): its final graph is the complete graph
`K_n` on the vertex set of `G`, i.e. `⊤ : SimpleGraph V`. -/
def Percolates (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  finalGraph H G = ⊤

end FMS1


