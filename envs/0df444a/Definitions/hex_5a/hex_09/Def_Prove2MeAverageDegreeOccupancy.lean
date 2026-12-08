-- Prove2me | Definitions.hex_5a.hex_09.Def_Prove2MeAverageDegreeOccupancy
-- name    : Prove2MeAverageDegreeOccupancy
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T04:51:41.10678+00:00
-- url     : https://prove2.me/theorems/5a09c527-9d8b-5cd5-9dc6-c2843af3bd6b
-- title:
--   Buys–van den Heuvel–Kang hard-core occupancy at average degree — definitions
-- statement:
--   The triangle predicate excludes three pairwise adjacent vertices. Average degree counts ordered adjacent pairs per vertex. The occupancy is weighted cardinality over total weight and vertex count, summing only over independent vertex subsets. W is the supremum of the nonnegative solutions to w exp(w) = x, the principal branch for nonnegative x.
-- source:
--   Buys–van den Heuvel–Kang, Triangle-free graphs with the fewest independent sets, Conjecture 12 and Conjecture 12 redux, https://arxiv.org/pdf/2503.10002v2#page=10

import Mathlib

namespace Prove2MeAverageDegreeOccupancy

def TriangleFree {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a

noncomputable def avgDegree {V : Type} [Fintype V] (G : SimpleGraph V) : ℝ := by
  classical
  exact (∑ u : V, ∑ v : V, if G.Adj u v then (1 : ℝ) else 0) / Fintype.card V

noncomputable def independentSets {V : Type} [Fintype V] (G : SimpleGraph V) :
    Finset (Finset V) := by
  classical
  exact Finset.univ.powerset.filter
    (fun S => ∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v)

noncomputable def occupancy {V : Type} [Fintype V] (G : SimpleGraph V) (t : ℝ) : ℝ :=
  let sets := independentSets G
  (∑ S ∈ sets, (S.card : ℝ) * t^S.card) / (∑ S ∈ sets, t^S.card) / Fintype.card V

noncomputable def W (x : ℝ) : ℝ :=
  sSup {w : ℝ | 0 ≤ w ∧ w * Real.exp w = x}

end Prove2MeAverageDegreeOccupancy


