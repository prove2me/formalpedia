-- Prove2me | solution 1 for SquareMaximality.Multigraph.LabeledMultigraph.spanningTreeCount_pos_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:02:35.379882+00:00
-- url     : https://prove2.me/submissions/ab51fc7f-509e-4b8f-8574-6649db319167

import Definitions.hex_a0.hex_7e.Def_SquareMaximality_Multigraph_Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.SetTheory.Cardinal.Finite
import Definitions.hex_a2.hex_af.Def_SquareMaximality_Multigraph_Trees

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Multigraph
open SquareMaximality.Multigraph.LabeledMultigraph
variable {V E : Type*} (G : LabeledMultigraph V E)
namespace SquareMaximality.Multigraph.LabeledMultigraph
theorem _root_.solution [Fintype V] [Finite E] :
    0 < G.spanningTreeCount ↔ ∃ F : Finset E, G.IsSpanningTree F := by
  letI := Fintype.ofFinite E
  rw [spanningTreeCount, Finite.card_pos_iff]
  exact nonempty_subtype
end SquareMaximality.Multigraph.LabeledMultigraph
