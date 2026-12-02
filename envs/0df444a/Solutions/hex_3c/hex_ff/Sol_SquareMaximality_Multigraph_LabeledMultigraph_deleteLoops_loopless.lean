-- Prove2me | solution 1 for SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_loopless
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:00:00.512688+00:00
-- url     : https://prove2.me/submissions/3e3256a5-6601-488f-8a06-296444d895a0

import Mathlib.Combinatorics.Graph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_a0.hex_7e.Def_SquareMaximality_Multigraph_Basic

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Multigraph
open SquareMaximality.Multigraph.LabeledMultigraph
variable {V E : Type*} (G : LabeledMultigraph V E)
variable {e : E} {u v : V}
namespace SquareMaximality.Multigraph.LabeledMultigraph
theorem _root_.solution (e : G.NonLoopEdge) : ¬G.deleteLoops.IsLoop e := by
  exact e.2
end SquareMaximality.Multigraph.LabeledMultigraph
