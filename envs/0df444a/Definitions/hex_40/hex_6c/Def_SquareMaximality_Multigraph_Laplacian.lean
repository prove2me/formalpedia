-- Prove2me | Definitions.hex_40.hex_6c.Def_SquareMaximality_Multigraph_Laplacian
-- name    : SquareMaximality_Multigraph_Laplacian
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T09:00:41.684883+00:00
-- url     : https://prove2.me/theorems/406c324e-4347-5145-9f7a-87d1cc023f0a
-- title:
--   Laplacian
-- statement:
--   Definitions and structural lemmas for Laplacian, from Jiechen Zhang (novou/square-maximality-palomar; see pinned Apache-2.0 LICENSE)'s pinned Square maximality for spanning trees of square-lattice graphs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/Laplacian.lean

import Definitions.hex_a0.hex_7e.Def_SquareMaximality_Multigraph_Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Theorems.hex_32.hex_21.Thm_SquareMaximality_Multigraph_LabeledMultigraph_deleteLoops_connected
import Theorems.hex_f2.hex_82.Thm_SquareMaximality_Multigraph_LabeledMultigraph_deleteLoops_ends
import Theorems.hex_9b.hex_77.Thm_SquareMaximality_Multigraph_LabeledMultigraph_deleteLoops_isLink
import Theorems.hex_ae.hex_97.Thm_SquareMaximality_Multigraph_LabeledMultigraph_deleteLoops_toSimpleGraph
import Theorems.hex_0f.hex_89.Thm_SquareMaximality_Multigraph_LabeledMultigraph_not_isLoop_of_isLink_of_ne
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
open scoped Matrix
variable {V E : Type*} (G : LabeledMultigraph V E)
noncomputable local instance laplacianDecidableEqVertex : DecidableEq V := Classical.decEq V
abbrev LinkEdge (u v : V) := {e : E // G.IsLink e u v}
noncomputable def linkEdgeSwapEquiv (u v : V) : G.LinkEdge u v ≃ G.LinkEdge v u where
  toFun e := ⟨e.1, (G.isLink_comm e.1 u v).mp e.2⟩
  invFun e := ⟨e.1, (G.isLink_comm e.1 v u).mp e.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
noncomputable def edgeMultiplicity [Finite E] (u v : V) : ℕ :=
  Nat.card (G.LinkEdge u v)
noncomputable def adjacencyMultiplicity [Finite E] (u v : V) : ℕ :=
  if u = v then 0 else G.edgeMultiplicity u v
@[simp]
theorem adjacencyMultiplicity_self [Finite E] (u : V) :
    G.adjacencyMultiplicity u u = 0 := by
  simp [adjacencyMultiplicity]
def deleteLoopsLinkEquiv {u v : V} (h : u ≠ v) :
    G.deleteLoops.LinkEdge u v ≃ G.LinkEdge u v where
  toFun e := ⟨e.1.1, e.2⟩
  invFun e := ⟨⟨e.1, G.not_isLoop_of_isLink_of_ne e.2 h⟩, e.2⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl
noncomputable def adjacencyMatrix [Finite E] : Matrix V V ℕ :=
  Matrix.of G.adjacencyMultiplicity
noncomputable def degree [Fintype V] [Finite E] (u : V) : ℕ :=
  ∑ v, G.adjacencyMultiplicity u v
noncomputable def laplacian (R : Type*) [CommRing R] [Fintype V] [Finite E] :
    Matrix V V R :=
  Matrix.of fun u v ↦
    if u = v then (G.degree u : R) else -(G.adjacencyMultiplicity u v : R)
abbrev AwayFrom (root : V) := {v : V // v ≠ root}
noncomputable def reducedLaplacian (R : Type*) [CommRing R] [Fintype V] [Finite E]
    (root : V) : Matrix (AwayFrom root) (AwayFrom root) R :=
  (G.laplacian R).submatrix Subtype.val Subtype.val
end LabeledMultigraph
end SquareMaximality.Multigraph


