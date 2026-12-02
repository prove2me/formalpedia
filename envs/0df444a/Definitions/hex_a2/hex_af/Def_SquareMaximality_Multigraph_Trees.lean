-- Prove2me | Definitions.hex_a2.hex_af.Def_SquareMaximality_Multigraph_Trees
-- name    : SquareMaximality_Multigraph_Trees
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T09:00:43.063155+00:00
-- url     : https://prove2.me/theorems/a2afcd08-295e-5846-a56a-4907ec66fae8
-- title:
--   Trees
-- statement:
--   Definitions and structural lemmas for Trees, from Jiechen Zhang (novou/square-maximality-palomar; see pinned Apache-2.0 LICENSE)'s pinned Square maximality for spanning trees of square-lattice graphs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/Trees.lean

import Definitions.hex_a0.hex_7e.Def_SquareMaximality_Multigraph_Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.SetTheory.Cardinal.Finite
import Theorems.hex_32.hex_21.Thm_SquareMaximality_Multigraph_LabeledMultigraph_deleteLoops_connected
import Theorems.hex_f2.hex_82.Thm_SquareMaximality_Multigraph_LabeledMultigraph_deleteLoops_ends
import Theorems.hex_9b.hex_77.Thm_SquareMaximality_Multigraph_LabeledMultigraph_deleteLoops_isLink
import Theorems.hex_ae.hex_97.Thm_SquareMaximality_Multigraph_LabeledMultigraph_deleteLoops_toSimpleGraph
import Theorems.hex_b0.hex_cb.Thm_SquareMaximality_Multigraph_LabeledMultigraph_toGraph_adj
import Theorems.hex_ef.hex_1f.Thm_SquareMaximality_Multigraph_LabeledMultigraph_toGraph_edgeSet
import Theorems.hex_e1.hex_28.Thm_SquareMaximality_Multigraph_LabeledMultigraph_toGraph_isLink
import Theorems.hex_bf.hex_e4.Thm_SquareMaximality_Multigraph_LabeledMultigraph_toGraph_vertexSet
import Theorems.hex_b3.hex_40.Thm_SquareMaximality_Multigraph_LabeledMultigraph_toSimpleGraph_adj
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_connected
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_ends
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_isLink
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_toSimpleGraph
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.toGraph_adj
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.toGraph_edgeSet
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.toGraph_isLink
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.toGraph_vertexSet
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.toSimpleGraph_adj


set_option autoImplicit true
set_option autoImplicit false
namespace SquareMaximality.Multigraph
namespace LabeledMultigraph
variable {V E : Type*} (G : LabeledMultigraph V E)
def simpleGraphOn (F : Set E) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ e ∈ F, G.IsLink e u v
  symm := {
    symm := fun u v h ↦
      ⟨h.1.symm, h.2.imp fun e he ↦ ⟨he.1, (G.isLink_comm e u v).mp he.2⟩⟩
  }
  loopless := {
    irrefl := fun _ h ↦ h.1 rfl
  }
@[simp]
theorem simpleGraphOn_adj (F : Set E) (u v : V) :
    (G.simpleGraphOn F).Adj u v ↔ u ≠ v ∧ ∃ e ∈ F, G.IsLink e u v :=
  Iff.rfl
@[simp]
theorem simpleGraphOn_univ : G.simpleGraphOn Set.univ = G.toSimpleGraph := by
  ext u v
  simp only [simpleGraphOn_adj, Set.mem_univ, true_and, toSimpleGraph_adj]
def IsSpanningTree [Fintype V] (F : Finset E) : Prop :=
  (∀ e ∈ F, ¬G.IsLoop e) ∧
    (G.simpleGraphOn (F : Set E)).Connected ∧
    F.card + 1 = Fintype.card V
namespace IsSpanningTree
variable [Fintype V] {G : LabeledMultigraph V E} {F : Finset E}
theorem loopless (hF : G.IsSpanningTree F) {e : E} (he : e ∈ F) : ¬G.IsLoop e :=
  hF.1 e he
theorem selected_connected (hF : G.IsSpanningTree F) :
    (G.simpleGraphOn (F : Set E)).Connected :=
  hF.2.1
theorem card_edges_add_one (hF : G.IsSpanningTree F) :
    F.card + 1 = Fintype.card V :=
  hF.2.2
end IsSpanningTree
abbrev SpanningTree [Fintype V] [Finite E] :=
  {F : Finset E // G.IsSpanningTree F}
section LoopDeletion
noncomputable local instance treeDecidableEqVertex : DecidableEq V := Classical.decEq V
noncomputable local instance treeDecidableNonLoop : DecidablePred (fun e : E ↦ ¬G.IsLoop e) :=
  Classical.decPred _
def forgetNonLoopEdges (F : Finset G.NonLoopEdge) : Finset E :=
  F.map (Function.Embedding.subtype _)
noncomputable def attachNonLoopEdges (F : Finset E) : Finset G.NonLoopEdge :=
  F.subtype fun e ↦ ¬G.IsLoop e
theorem forget_attachNonLoopEdges {F : Finset E} (hF : ∀ e ∈ F, ¬G.IsLoop e) :
    G.forgetNonLoopEdges (G.attachNonLoopEdges F) = F := by
  classical
  simpa [forgetNonLoopEdges, attachNonLoopEdges] using Finset.subtype_map_of_mem hF
@[simp]
theorem attach_forgetNonLoopEdges (F : Finset G.NonLoopEdge) :
    G.attachNonLoopEdges (G.forgetNonLoopEdges F) = F := by
  classical
  ext e
  simp [attachNonLoopEdges, forgetNonLoopEdges, e.2]
theorem simpleGraphOn_forgetNonLoopEdges (F : Finset G.NonLoopEdge) :
    G.simpleGraphOn (G.forgetNonLoopEdges F : Set E) =
      G.deleteLoops.simpleGraphOn (F : Set G.NonLoopEdge) := by
  classical
  ext u v
  simp [forgetNonLoopEdges]
theorem simpleGraphOn_attachNonLoopEdges {F : Finset E}
    (hF : ∀ e ∈ F, ¬G.IsLoop e) :
    G.deleteLoops.simpleGraphOn (G.attachNonLoopEdges F : Set G.NonLoopEdge) =
      G.simpleGraphOn (F : Set E) := by
  rw [← G.simpleGraphOn_forgetNonLoopEdges (G.attachNonLoopEdges F),
    G.forget_attachNonLoopEdges hF]
variable [Fintype V] [Finite E]
def forgetSpanningTree (T : G.deleteLoops.SpanningTree) : G.SpanningTree := by
  refine ⟨G.forgetNonLoopEdges T.1, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp he
    exact e'.2
  · rw [G.simpleGraphOn_forgetNonLoopEdges]
    exact T.2.selected_connected
  · simpa [forgetNonLoopEdges] using T.2.card_edges_add_one
noncomputable def attachSpanningTree (T : G.SpanningTree) :
    G.deleteLoops.SpanningTree := by
  have hloop : ∀ e ∈ T.1, ¬G.IsLoop e := fun _ he ↦ T.2.loopless he
  refine ⟨G.attachNonLoopEdges T.1, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · intro e _
    exact e.2
  · rw [G.simpleGraphOn_attachNonLoopEdges hloop]
    exact T.2.selected_connected
  · simpa [attachNonLoopEdges, Finset.filter_eq_self.2 hloop] using
      T.2.card_edges_add_one
noncomputable def spanningTreeDeleteLoopsEquiv :
    G.deleteLoops.SpanningTree ≃ G.SpanningTree where
  toFun := G.forgetSpanningTree
  invFun := G.attachSpanningTree
  left_inv T := Subtype.ext (G.attach_forgetNonLoopEdges T.1)
  right_inv T := Subtype.ext (G.forget_attachNonLoopEdges fun _ he ↦ T.2.loopless he)
end LoopDeletion
noncomputable def spanningTreeCount [Fintype V] [Finite E] : ℕ :=
  Nat.card G.SpanningTree
end LabeledMultigraph
end SquareMaximality.Multigraph


