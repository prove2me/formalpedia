-- Prove2me | Definitions.hex_e6.hex_a0.Def_KidneyCore_FractionalExchange
-- name    : KidneyCore_FractionalExchange
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:35:36.121563+00:00
-- url     : https://prove2.me/theorems/e6a097f2-77e1-5416-b8d8-39011aee675b
-- title:
--   Fractional exchanges and organization utility floors
-- statement:
--   A fractional exchange is a finitely supported nonnegative weighting of allowed directed cycles whose total incident weight at every vertex is at most one. Its utility for organization $i$ is $\sum_c |U_i\cap c|y_c$, and its integer target is the natural-number floor of that quantity.
-- source:
--   arXiv:2602.10725v2, Fractional exchange (Section 2)

import Definitions.hex_6b.hex_4a.Def_KidneyCore_organizationUtility

namespace KidneyCore

/-- A finitely supported weighting of directed cycles. -/
structure FractionalExchange {V : Type*} (G : CompatibilityGraph V) where
  terms : List (DirectedCycle G × ℝ)

namespace FractionalExchange

variable {V Org : Type*} {G : CompatibilityGraph V}

/-- Total fractional weight incident to a vertex. -/
noncomputable def vertexLoad (y : FractionalExchange G) (v : V) : ℝ := by
  classical
  exact (y.terms.map fun t => if t.1.Covers v then t.2 else 0).sum

/-- The paper's fractional-exchange constraints: nonnegative weights and load at most one. -/
def IsFeasible (y : FractionalExchange G) : Prop :=
  (∀ t ∈ y.terms, 0 ≤ t.2) ∧ ∀ v, y.vertexLoad v ≤ 1

/-- The fractional utility assigned to organization `i`. -/
noncomputable def utility [Finite V] (E : Economy Org V) (y : FractionalExchange E.graph)
    (i : Org) : ℝ := by
  classical
  exact (y.terms.map fun t => t.2 * ∑ j, if E.owner (t.1.vertex j) = i ∧
    E.utilityBearing (t.1.vertex j) then (1 : ℝ) else 0).sum

/-- The natural-number floor of a nonnegative fractional utility. -/
noncomputable def utilityFloor [Finite V] (E : Economy Org V)
    (y : FractionalExchange E.graph) (i : Org) : ℕ :=
  Int.toNat ⌊y.utility E i⌋

end FractionalExchange

end KidneyCore


