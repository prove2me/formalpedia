-- Prove2me | Definitions.hex_f1.hex_af.Def_T69S03ForestQuota
-- name    : T69S03ForestQuota
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T11:36:49.776693+00:00
-- url     : https://prove2.me/theorems/f1af7f2a-1789-5829-8066-10718f786975
-- title:
--   Finite forests, connected-component sizes, and quota endpoint
-- statement:
--   Def.lean models the forest using SimpleGraph.IsAcyclic, computes component sizes from the actual connected-component supports, and defines the quota count as the minimum number of components whose total size reaches k. It counts induced undirected edges by ordered adjacent pairs divided by two. The proposition gives both the universal upper bound and an attaining k-vertex witness; it does not define the quota from the edge optimum.
-- source:
--   S03:307

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sum

namespace ForestQuotaEndpoint

noncomputable def componentSize {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (C : G.ConnectedComponent) : ℕ := by
  classical
  exact (Finset.univ.filter fun v : V => v ∈ C.supp).card

/-- Total vertex mass in a finite set of the graph's connected components. -/
noncomputable def componentMass {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A : Finset G.ConnectedComponent) : ℕ :=
  ∑ C ∈ A, componentSize G C

/--
`quotaComponentCount G k c` says that `c` components suffice to contain at
least `k` vertices, while every set of fewer components has mass below `k`.
Thus `c` is the minimum number of original connected components needed; this
is defined from component sizes, independently of any induced-edge objective.
The zero-quota convention is `c = 0`.
-/
noncomputable def quotaComponentCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k c : ℕ) : Prop :=
  if k = 0 then c = 0 else
    0 < c ∧
      (∃ A : Finset G.ConnectedComponent,
        A.card = c ∧ k ≤ componentMass G A) ∧
      (∀ A : Finset G.ConnectedComponent, A.card < c → componentMass G A < k)

/-- Number of undirected edges induced by a vertex set, counted via ordered
adjacent pairs and division by two. -/
def inducedEdgeCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℕ :=
  ((Finset.univ.filter fun p : V × V =>
    p.1 ∈ S ∧ p.2 ∈ S ∧ G.Adj p.1 p.2).card) / 2

/--
For a finite forest and a quota `k`, the maximum number of induced edges is
`k - c`, where `c` is the least number of original connected components whose
sizes sum to at least `k` (and `c = 0` for `k = 0`). Both the upper bound for
every `k`-vertex set and an attaining witness are included.
-/
def ForestQuotaEndpointStatement : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], ∀ k, k ≤ Fintype.card V → G.IsAcyclic →
    ∀ c, quotaComponentCount G k c →
      (∀ S : Finset V, S.card = k → inducedEdgeCount G S ≤ k - c) ∧
      (∃ S : Finset V, S.card = k ∧ inducedEdgeCount G S = k - c)

end ForestQuotaEndpoint


