-- Prove2me | solution 1 for WassermanFaust.SignedGraph.triangle
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:08:48.703584+00:00
-- url     : https://prove2.me/submissions/791bdad5-a3f1-44c9-b94e-10083bef9379

import Mathlib
import Definitions.hex_a1.hex_77.Def_WF_Balance

section
open SimpleGraph

namespace WassermanFaust

namespace SignedGraph

variable {V : Type*} (S : SignedGraph V)

variable {S}

lemma negCount_nil {u : V} : S.negCount (Walk.nil : S.graph.Walk u u) = 0 := rfl

lemma negCount_cons {u v w : V} (h : S.graph.Adj u v) (p : S.graph.Walk v w) :
    S.negCount (Walk.cons h p) = S.negCount p + if S.negative s(u, v) then 1 else 0 := by
  simp [negCount, List.countP_cons]

lemma cast_negCount_cons {u v w : V} (h : S.graph.Adj u v) (p : S.graph.Walk v w) :
    (S.negCount (Walk.cons h p) : ZMod 2) = S.sgn s(u, v) + S.negCount p := by
  rw [negCount_cons, sgn]; split_ifs <;> push_cast <;> ring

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
theorem solution {u v w : V} (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w)
    (hS : S.graph = ⊤) :
    ∃ c : S.graph.Walk u u, c.IsCycle ∧ c.length = 3 ∧
      (S.negCount c : ZMod 2) = S.sgn s(u, v) + S.sgn s(v, w) + S.sgn s(w, u) ∧
      S.negCount c = (if S.negative s(u, v) then 1 else 0) +
        (if S.negative s(v, w) then 1 else 0) + (if S.negative s(w, u) then 1 else 0) := by
  have a1 : S.graph.Adj u v := by rw [hS]; exact huv
  have a2 : S.graph.Adj v w := by rw [hS]; exact hvw
  have a3 : S.graph.Adj w u := by rw [hS]; exact huw.symm
  refine ⟨Walk.cons a1 (Walk.cons a2 (Walk.cons a3 Walk.nil)), ?_, rfl, ?_, ?_⟩
  · rw [Walk.cons_isCycle_iff]
    refine ⟨?_, ?_⟩
    · rw [Walk.isPath_def]; simp [hvw, huw.symm, huv.symm]
    · simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false]
      rintro (h | h) <;> simp_all
  · rw [cast_negCount_cons, cast_negCount_cons, cast_negCount_cons, negCount_nil]; push_cast; ring
  · rw [negCount_cons, negCount_cons, negCount_cons, negCount_nil]; ring
