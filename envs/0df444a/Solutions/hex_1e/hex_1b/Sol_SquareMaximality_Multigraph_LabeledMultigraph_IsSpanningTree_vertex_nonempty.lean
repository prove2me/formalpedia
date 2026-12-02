-- Prove2me | solution 1 for SquareMaximality.Multigraph.LabeledMultigraph.IsSpanningTree.vertex_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:03:18.776314+00:00
-- url     : https://prove2.me/submissions/712464a1-6882-4797-8bfc-2755067810c2

import Definitions.hex_a0.hex_7e.Def_SquareMaximality_Multigraph_Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.SetTheory.Cardinal.Finite
import Definitions.hex_a2.hex_af.Def_SquareMaximality_Multigraph_Trees

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Multigraph
open SquareMaximality.Multigraph.LabeledMultigraph
variable {V E : Type*} (G : LabeledMultigraph V E)
open SquareMaximality.Multigraph.LabeledMultigraph.IsSpanningTree
variable [Fintype V] {G : LabeledMultigraph V E} {F : Finset E}
namespace SquareMaximality.Multigraph.LabeledMultigraph.IsSpanningTree
theorem _root_.solution (hF : G.IsSpanningTree F) : Nonempty V := by
  rw [← Fintype.card_pos_iff]
  have hcard := hF.card_edges_add_one
  omega
end SquareMaximality.Multigraph.LabeledMultigraph.IsSpanningTree
