-- Prove2me | solution 1 for WassermanFaust.SignedGraph.isClusterable_iff
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:10:37.936046+00:00
-- url     : https://prove2.me/submissions/5c12ec97-2c76-4b01-9f34-8cc2882d5f5a

import Mathlib
import Definitions.hex_ff.hex_a3.Def_HL_Theorem
import Definitions.hex_a1.hex_77.Def_WF_Balance
import Theorems.hex_78.hex_9c.Thm_WassermanFaust_SignedGraph_cluster_of_negCount

section
open SimpleGraph

namespace WassermanFaust

namespace SignedGraph

variable {V : Type*} (S : SignedGraph V)

variable {S}

lemma negCount_cons {u v w : V} (h : S.graph.Adj u v) (p : S.graph.Walk v w) :
    S.negCount (Walk.cons h p) = S.negCount p + if S.negative s(u, v) then 1 else 0 := by
  simp [negCount, List.countP_cons]

end SignedGraph

namespace SignedDigraph

variable {V : Type*} (D : SignedDigraph V)

variable {D}

end SignedDigraph

end WassermanFaust
end

open SimpleGraph
open WassermanFaust
open WassermanFaust.SignedGraph
variable {V : Type*} (S : SignedGraph V)
variable {S}
theorem solution :
    S.IsClusterable ↔ ∀ (u : V) (c : S.graph.Walk u u), c.IsCycle → S.negCount c ≠ 1 := by
  classical
  constructor
  · rintro ⟨r, hr⟩ u c _ h
    exact (cluster_of_negCount hr c).2 h (r.refl u)
  · intro h
    -- the clusters are the connected components of the positive lines
    let P : SimpleGraph V := S.graph.deleteEdges {e | S.negative e = true}
    refine ⟨P.reachableSetoid, fun u v huv => ⟨fun hneg hreach => ?_, fun hnot => ?_⟩⟩
    · obtain ⟨p, hp⟩ := (P.reachable_comm.mp hreach).exists_isPath
      let q : S.graph.Walk v u := p.map (Hom.ofLE (S.graph.deleteEdges_le _))
      have hq : q.IsPath := (Walk.isPath_map_iff_of_injective Function.injective_id).mpr hp
      have hpos : ∀ e ∈ q.edges, S.negative e = false := by
        intro e he
        simp only [q, Walk.edges_map, List.mem_map] at he
        obtain ⟨e', he', rfl⟩ := he
        have := p.edges_subset_edgeSet he'
        simp only [P, edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_ofPred_eq] at this
        simpa [Hom.ofLE] using this.2
      have hcyc : (Walk.cons huv q).IsCycle :=
        (Walk.cons_isCycle_iff q huv).mpr ⟨hq, fun he => by simp [hpos _ he] at hneg⟩
      have hq0 : S.negCount q = 0 := List.countP_eq_zero.mpr fun e he => by simp [hpos e he]
      exact h u _ hcyc (by rw [negCount_cons, hq0, hneg]; rfl)
    · by_contra hn
      exact hnot (Adj.reachable ((deleteEdges_adj ..).mpr ⟨huv, by simpa using hn⟩))
