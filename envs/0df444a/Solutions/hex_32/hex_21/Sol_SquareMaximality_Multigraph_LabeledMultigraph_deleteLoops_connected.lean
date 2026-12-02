-- Prove2me | solution 1 for SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_connected
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:00:07.478182+00:00
-- url     : https://prove2.me/submissions/4bfe2136-4a3f-46eb-9eea-ceaa9baf465c

import Mathlib.Combinatorics.Graph.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_a0.hex_7e.Def_SquareMaximality_Multigraph_Basic
import Theorems.hex_ae.hex_97.Thm_SquareMaximality_Multigraph_LabeledMultigraph_deleteLoops_toSimpleGraph
attribute [local simp] SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_toSimpleGraph

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Multigraph
open SquareMaximality.Multigraph.LabeledMultigraph
variable {V E : Type*} (G : LabeledMultigraph V E)
variable {e : E} {u v : V}
namespace SquareMaximality.Multigraph.LabeledMultigraph
theorem _root_.solution : G.deleteLoops.Connected ↔ G.Connected := by
  rw [Connected, Connected, deleteLoops_toSimpleGraph]
end SquareMaximality.Multigraph.LabeledMultigraph
