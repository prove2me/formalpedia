-- Prove2me | solution 1 for SimpleGraph.colorable_of_maxDegree_le_of_cliqueFree
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T16:47:13.869126+00:00
-- url     : https://prove2.me/submissions/50c34afb-8bad-45c5-b580-636530a71aea

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Definitions.hex_32.hex_e2.Def_E617_Brooks
import Theorems.hex_d1.hex_c4.Thm_SimpleGraph_brooks_strong_ind

section
open scoped Finset

namespace SimpleGraph

section EarlierNeighbors

variable {V W : Type*}

end EarlierNeighbors

section SubgraphDegeneracy

variable {V W : Type*}

end SubgraphDegeneracy

section Greedy

variable {V : Type*}

end Greedy

section Helpers

variable {V : Type*}

end Helpers

section NonRegular

variable {V : Type*}

end NonRegular

section Brooks

variable {V : Type*}

/-- **Brooks' Theorem**: Every finite simple graph with `∀ v, G.degree v ≤ k` (`3 ≤ k`) that
contains no `(k + 1)`-clique is `k`-colorable. -/
theorem colorable_of_forall_degree_le_of_cliqueFree [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hk : 3 ≤ k) (hdeg : ∀ v, G.degree v ≤ k)
    (hclique : G.CliqueFree (k + 1)) : G.Colorable k :=
  brooks_strong_ind hk (Fintype.card V) G rfl hdeg hclique

end Brooks

section IndepBound

variable {V : Type*}

end IndepBound

end SimpleGraph
end

open scoped Finset
open SimpleGraph
variable {V : Type*}
theorem solution [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hk : 3 ≤ k) (hdeg : G.maxDegree ≤ k)
    (hclique : G.CliqueFree (k + 1)) : G.Colorable k :=
  colorable_of_forall_degree_le_of_cliqueFree hk
    (fun v ↦ (G.degree_le_maxDegree v).trans hdeg) hclique
