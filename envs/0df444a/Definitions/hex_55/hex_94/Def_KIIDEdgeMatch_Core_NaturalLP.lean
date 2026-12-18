-- Prove2me | Definitions.hex_55.hex_94.Def_KIIDEdgeMatch_Core_NaturalLP
-- name    : KIIDEdgeMatch_Core_NaturalLP
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:42:16.903579+00:00
-- url     : https://prove2.me/theorems/5594eff0-35f2-51be-abd3-13f8b2dd4e7c
-- title:
--   The Natural LP for KIID edge arrivals and its optimum $\mathrm{LP}^*$
-- statement:
--   A vector $x \in \mathbb R^E$ is **feasible for the Natural LP** if
--   $$\sum_{e\in S} x_e \le 1 - e^{-|S|}\quad \text{for every } u\in V \text{ and every } S\subseteq E(u) \qquad (2)$$
--   and $0 \le x_e \le 1$ for every $e\in E$. $\mathrm{LP}^*$ is the optimal value of $\max \sum_{e\in E} x_e$ over feasible $x$.
--
--   **Formalization Note** $\mathrm{LP}^*$ is the supremum of the objective values of feasible solutions; this set is nonempty ($x = 0$) and bounded by $|E|$, and the feasible set is a compact polytope, so the supremum is attained.
-- source:
--   Yilong Feng, Haolong Li, Xiaowei Wu, Online Matching with KIID Edge Arrivals, arXiv:2606.16537v1, Natural LP, p. 7 (PDF 8), and p. 8 (PDF 9)

import Mathlib
import Definitions.hex_21.hex_2e.Def_KIIDEdgeMatch_Core_TypeGraph

namespace KIIDEdgeMatch

open Classical

noncomputable section

namespace TypeGraph

variable {V E : Type*} [Fintype V] [Fintype E] (G : TypeGraph V E)

/-- **Feasibility for the Natural LP** of the KIID edge-arrival model (arXiv:2606.16537v1, p. 7,
PDF 8): `x ∈ ℝ^E` with `Σ_{e ∈ S} x_e ≤ 1 − e^{−|S|}` for every vertex `u` and every set
`S ⊆ E(u)` of edge types incident to `u` (Constraint (2)), and `0 ≤ x_e ≤ 1` for every `e`. -/
def IsLPFeasible (x : E → ℝ) : Prop :=
  (∀ u : V, ∀ S ⊆ G.incident u, ∑ e ∈ S, x e ≤ 1 - Real.exp (-(S.card : ℝ))) ∧
    ∀ e, 0 ≤ x e ∧ x e ≤ 1

/-- `LP*`, the optimal objective value `max Σ_{e ∈ E} x_e` of the Natural LP (p. 8, PDF 9).

**Formalization Note** The supremum is taken over the set of objective values of feasible
solutions. That set is nonempty (`x = 0` is feasible) and bounded above by `|E|` (`x_e ≤ 1`); the
feasible set is a compact polytope, so the supremum is attained, as the paper's "optimal solution"
presumes. -/
def LPstar : ℝ := sSup {t : ℝ | ∃ x : E → ℝ, G.IsLPFeasible x ∧ t = ∑ e, x e}

end TypeGraph

end

end KIIDEdgeMatch


