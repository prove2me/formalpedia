-- Prove2me | Definitions.hex_5a.hex_b2.Def_InflMaxAdapt_DP
-- name    : InflMaxAdapt_DP
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T13:00:54.363454+00:00
-- url     : https://prove2.me/theorems/5ab25cbe-e99b-5e78-b880-c5396c228464
-- title:
--   Dynamic programs for adaptive influence maximization
-- statement:
--   Dynamic programs for adaptive influence maximization over the set of active vertices.
--
--   Let $V$ be a finite vertex set. In the **arc model** each ordered pair $(x,y)$ is a live arc independently with probability $p(x,y)$; in the **edge model** each unordered pair $e$ is a live edge independently with probability $q(e)$. Suppose the set $W\subseteq V$ is already active and we probe a vertex $v$. The newly activated vertices are
--   $$\mathrm{New}(A,W,v)=\begin{cases}\emptyset,& v\in W,\\ \{\text{vertices reachable from } v \text{ by live arcs (edges) with both ends outside } W\},& v\notin W.\end{cases}$$
--
--   The dynamic program with $m$ probes left is defined by
--   $$\mathrm{DP}_0(W)=|W|,\qquad \mathrm{DP}_{m+1}(W)=\max_{v\in V}\ \mathbb E_A\big[\mathrm{DP}_m\big(W\cup \mathrm{New}(A,W,v)\big)\big],$$
--   where $A$ is a fresh random live arc (edge) set; for empty $V$ it is $|W|$. `arcDP p m W` and `edgeDP q m W` are the arc- and edge-model versions.
--
--   Because arcs or edges touching an active vertex have already been inspected, while the remaining ones are still fresh, $\mathrm{DP}_k(\emptyset)$ is the optimal expected number of vertices activated by an adaptive policy with $k$ seeds. This is the content of footnote 3 of the source: the adaptive value only depends on the law of the final active set, which is the same for the directed model with $p(u,v)=p(v,u)$ and the undirected edge model.
-- source:
--   de Azevedo–Hennebelle, Adaptivity Gaps for Influence Maximization: Percolation and Depletion, Section 2, footnote 3 (adaptive value via the law of the active set)

import Mathlib
import Definitions.hex_35.hex_24.Def_InflMaxAdapt_arcWeight
import Definitions.hex_d0.hex_4c.Def_InflMaxAdapt_arcCascade
import Definitions.hex_93.hex_3a.Def_InflMaxAdapt_edgeWeight
import Definitions.hex_b8.hex_a9.Def_InflMaxAdapt_edgeCascade

namespace InflMaxAdapt

/-- New activations in the arc model: if the set `W` is already active, probing `v` activates
the vertices reachable from `v` by live arcs avoiding `W` (nothing if `v ∈ W`). -/
noncomputable def arcNew {V : Type} [Fintype V] [DecidableEq V] (A : Finset (V × V))
    (W : Finset V) (v : V) : Finset V :=
  if v ∈ W then ∅ else arcCascade (A.filter fun a => a.1 ∉ W ∧ a.2 ∉ W) {v}

/-- New activations in the undirected-edge model: the vertices joined to `v` by live edges
avoiding `W` (nothing if `v ∈ W`). -/
noncomputable def edgeNew {V : Type} [Fintype V] [DecidableEq V] (E : Finset (Sym2 V))
    (W : Finset V) (v : V) : Finset V :=
  if v ∈ W then ∅ else edgeCascade (E.filter fun e => ∀ x ∈ e, x ∉ W) {v}

/-- The optimal expected final number of active vertices with `m` probes left, when the set
`W` is already active, in the arc model (dynamic programming over the active set). For empty
`V` it is `|W|`. -/
noncomputable def arcDP {V : Type} [Fintype V] [DecidableEq V] (p : V → V → ℝ) :
    ℕ → Finset V → ℝ
  | 0, W => (W.card : ℝ)
  | m + 1, W =>
    if h : (Finset.univ : Finset V).Nonempty then
      Finset.univ.sup' h fun v => ∑ A : Finset (V × V), arcWeight p A * arcDP p m (W ∪ arcNew A W v)
    else (W.card : ℝ)

/-- The same dynamic program in the undirected-edge model. -/
noncomputable def edgeDP {V : Type} [Fintype V] [DecidableEq V] (q : Sym2 V → ℝ) :
    ℕ → Finset V → ℝ
  | 0, W => (W.card : ℝ)
  | m + 1, W =>
    if h : (Finset.univ : Finset V).Nonempty then
      Finset.univ.sup' h fun v => ∑ E : Finset (Sym2 V), edgeWeight q E * edgeDP q m (W ∪ edgeNew E W v)
    else (W.card : ℝ)

end InflMaxAdapt


