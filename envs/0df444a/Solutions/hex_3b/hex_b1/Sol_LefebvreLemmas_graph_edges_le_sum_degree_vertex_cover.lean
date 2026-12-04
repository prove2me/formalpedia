-- Prove2me | solution 1 for LefebvreLemmas.graph_edges_le_sum_degree_vertex_cover
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:06:00.757476+00:00
-- url     : https://prove2.me/submissions/cc399957-b7c0-4982-b980-4ae47e5b46bc

import Mathlib

set_option autoImplicit false
theorem solution {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {C : Finset V}
    (hC : ∀ u v, G.Adj u v → u ∈ C ∨ v ∈ C) :
    G.edgeFinset.card ≤ ∑ v ∈ C, G.degree v := by
  classical
  have hsub : G.edgeFinset ⊆ C.biUnion (fun x => G.incidenceFinset x) := by
    intro e he
    obtain ⟨u, v⟩ := e
    have ha : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he
    rcases hC u v ha with hu | hv
    · exact Finset.mem_biUnion.mpr ⟨u, hu, (G.mem_incidenceFinset _ _).mpr ((G.mk'_mem_incidenceSet_left_iff).mpr ha)⟩
    · exact Finset.mem_biUnion.mpr ⟨v, hv, (G.mem_incidenceFinset _ _).mpr ((G.mk'_mem_incidenceSet_right_iff).mpr ha)⟩
  calc
    _ ≤ (C.biUnion (fun x => G.incidenceFinset x)).card := Finset.card_le_card hsub
    _ ≤ ∑ v ∈ C, (G.incidenceFinset v).card := Finset.card_biUnion_le
    _ = _ := by simp
