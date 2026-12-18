-- Prove2me | Definitions.hex_31.hex_71.Def_KIIDEdgeMatch_Core_OnlineAlg
-- name    : KIIDEdgeMatch_Core_OnlineAlg
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:42:28.378201+00:00
-- url     : https://prove2.me/theorems/31711f36-1b8a-5a67-8215-4c77dc53bee9
-- title:
--   Online algorithms (randomized, history-dependent) and $\mathbb E[\mathrm{ALG}]$
-- statement:
--   An **online algorithm** knows the type-graph. When the edge $e_k$ arrives in round $k$ it sees the earlier arrivals $e_1,\dots,e_{k-1}$ and its own earlier decisions, and it selects $e_k$ with a probability $p \in [0,1]$ that may depend on all of this (a randomized, history-dependent rule; a deterministic algorithm has $p\in\{0,1\}$). Selection is allowed only if both endpoints of $e_k$ are unmatched; otherwise $e_k$ is rejected. $\mathrm{ALG}$ is the number of selected edges.
--
--   $\mathbb E[\mathrm{ALG}]$ is computed by backward recursion over histories $h$ with $r$ rounds remaining: $V_0(h) = 0$ and
--   $$V_{r+1}(h) = \sum_{e\in E}\tfrac1{|E|}\Big(\mathbf 1[e \text{ matchable after } h]\big(p(h,e)\,(1+V_r(h\cdot(e,\text{sel}))) + (1-p(h,e))\,V_r(h\cdot(e,\text{rej}))\big) + \mathbf 1[\text{not}]\,V_r(h\cdot(e,\text{rej}))\Big),$$
--   and $\mathbb E[\mathrm{ALG}] = V_m(\emptyset)$ with every vertex initially unmatched.
--
--   **Formalization Note** The selection probability as a function of the public history is a behavioural strategy; by Kuhn's theorem every algorithm using internal random bits induces such probabilities with the same distribution of outcomes. Where an algorithm may depend on the type-graph (Theorem 3.1), it is a function of $G$.
-- source:
--   Yilong Feng, Haolong Li, Xiaowei Wu, Online Matching with KIID Edge Arrivals, arXiv:2606.16537v1, §2, p. 7 (PDF 8); §4, p. 19 (PDF 20)

import Mathlib
import Definitions.hex_21.hex_2e.Def_KIIDEdgeMatch_Core_TypeGraph

namespace KIIDEdgeMatch

open Classical

noncomputable section

/-- An **online algorithm** for online matching with KIID edge arrivals (arXiv:2606.16537v1, §2,
p. 7, PDF 8), randomized and history-dependent. A history `h : List (E × Bool)` lists the edges
`e_1, …, e_{k−1}` that have arrived so far together with the algorithm's decisions (`true` =
selected); its length is the number of past rounds. On the arrival of `e_k = e` after history `h`
the algorithm selects `e` with probability `prob h e ∈ [0, 1]`; a deterministic algorithm has
`prob h e ∈ {0, 1}`.

The algorithm is chosen knowing the type-graph (it is a function of `G` wherever the type-graph
matters), so it may use offline information such as `m`, `M*` or `LP*`. The feasibility constraint
(both endpoints of `e_k` unmatched) is enforced by `TypeGraph.algValue`, which ignores `prob h e`
when `e` cannot be matched.

**Formalization Note** The selection probability is a function of the whole public history
(arrivals and own decisions), i.e. a behavioural strategy; by Kuhn's theorem every algorithm that
uses internal random bits induces such probabilities with the same distribution of outcomes. -/
structure OnlineAlg (E : Type*) where
  /-- The probability of selecting the arriving edge `e` after history `h`. -/
  prob : List (E × Bool) → E → ℝ
  prob_nonneg : ∀ h e, 0 ≤ prob h e
  prob_le_one : ∀ h e, prob h e ≤ 1

namespace TypeGraph

variable {V E : Type*} [Fintype V] [Fintype E] (G : TypeGraph V E)

/-- The vertices matched after history `h`: the endpoints of the selected edges. -/
def histMatched (h : List (E × Bool)) : Set V :=
  {v | ∃ p ∈ h, p.2 = true ∧ v ∈ G.ends p.1}

/-- After history `h` the edge type `e` can be matched: both its endpoints are unmatched. -/
def CanMatch (h : List (E × Bool)) (e : E) : Prop :=
  ∀ v ∈ G.ends e, v ∉ G.histMatched h

/-- The expected number of edges the online algorithm `A` still selects when `r` rounds remain
after history `h`, by backward recursion over the uniform arrival of the next edge type:
`V_{r+1}(h) = Σ_{e ∈ E} (1/|E|) · [p·(1 + V_r(h·(e, sel))) + (1 − p)·V_r(h·(e, rej))]` with
`p = A.prob h e` if `e` can be matched after `h`, and `V_r(h·(e, rej))` otherwise; `V_0 = 0`. -/
def algValue (A : OnlineAlg E) : ℕ → List (E × Bool) → ℝ
  | 0, _ => 0
  | r + 1, h => ∑ e : E, (1 / (Fintype.card E : ℝ)) *
      (if G.CanMatch h e then
        A.prob h e * (1 + algValue A r (h ++ [(e, true)])) +
          (1 - A.prob h e) * algValue A r (h ++ [(e, false)])
      else algValue A r (h ++ [(e, false)]))

/-- `E[ALG]`: the expected number of edges matched by the online algorithm `A` over the `m = |E|`
KIID arrivals (and its internal randomness), starting with every vertex unmatched (p. 7). -/
def expAlg (A : OnlineAlg E) : ℝ := G.algValue A G.m []

end TypeGraph

end

end KIIDEdgeMatch


