-- Prove2me | Definitions.hex_a0.hex_7e.Def_SquareMaximality_Multigraph_Basic
-- name    : SquareMaximality_Multigraph_Basic
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T08:57:57.654609+00:00
-- url     : https://prove2.me/theorems/a07e6c41-2f8a-5806-9d44-b4c79b41331c
-- title:
--   Basic
-- statement:
--   Definitions and structural lemmas for Basic, from Jiechen Zhang (novou/square-maximality-palomar; see pinned Apache-2.0 LICENSE)'s pinned Square maximality for spanning trees of square-lattice graphs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/Basic.lean

import Mathlib.Combinatorics.Graph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
set_option autoImplicit true
set_option autoImplicit false
namespace SquareMaximality.Multigraph
structure LabeledMultigraph (V E : Type*) where
  ends : E → Sym2 V
namespace LabeledMultigraph
variable {V E : Type*} (G : LabeledMultigraph V E)
variable {e : E} {u v : V}
def IsLink (e : E) (u v : V) : Prop := G.ends e = s(u, v)
@[simp]
theorem isLink_comm (e : E) (u v : V) : G.IsLink e u v ↔ G.IsLink e v u := by
  simp only [IsLink]
  rw [Sym2.eq_swap]
def IsLoopAt (e : E) (v : V) : Prop := G.IsLink e v v
def IsLoop (e : E) : Prop := (G.ends e).IsDiag
abbrev NonLoopEdge := {e : E // ¬G.IsLoop e}
def deleteLoops : LabeledMultigraph V G.NonLoopEdge where
  ends e := G.ends e.1
def toGraph : Graph V E where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e u v := G.IsLink e u v
  isLink_symm _ _ := {
    symm := fun u v h ↦ (G.isLink_comm _ u v).mp h
  }
  eq_or_eq_of_isLink_of_isLink := by
    intro e u v x y huv hxy
    have hpair : s(u, v) = s(x, y) := by
      rw [← huv, ← hxy]
    exact (Sym2.eq_iff.mp hpair).elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)
  edge_mem_iff_exists_isLink := by
    intro e
    constructor
    · intro _
      induction hends : G.ends e using Sym2.inductionOn with
      | _ u v => exact ⟨u, v, hends⟩
    · intro _
      exact Set.mem_univ e
  left_mem_of_isLink := by
    intro _ _ _ _
    exact Set.mem_univ _
def toSimpleGraph : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ e, G.IsLink e u v
  symm := {
    symm := fun u v h ↦
      ⟨h.1.symm, h.2.imp fun e he ↦ (G.isLink_comm e u v).mp he⟩
  }
  loopless := {
    irrefl := fun _ h ↦ h.1 rfl
  }
def Connected : Prop := G.toSimpleGraph.Connected
end LabeledMultigraph
end SquareMaximality.Multigraph


