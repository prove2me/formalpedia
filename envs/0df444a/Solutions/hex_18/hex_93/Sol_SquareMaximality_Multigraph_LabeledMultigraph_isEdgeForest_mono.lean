-- Prove2me | solution 1 for SquareMaximality.Multigraph.LabeledMultigraph.isEdgeForest_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:25:56.234141+00:00
-- url     : https://prove2.me/submissions/78b41382-680b-40fd-9a36-95fccb04c030

import Definitions.hex_98.hex_4e.Def_SquareMaximality_Multigraph_All
import Mathlib.Data.Real.Basic
import Definitions.hex_cd.hex_27.Def_SquareMaximality_Multigraph_Events

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Multigraph
open SquareMaximality.Multigraph.LabeledMultigraph
variable {V E : Type*} (G : LabeledMultigraph V E)
variable [Fintype V] [Fintype E]
namespace SquareMaximality.Multigraph.LabeledMultigraph
theorem _root_.solution {F F' : Finset E}
    (hF' : G.IsEdgeForest F') (hFF' : F ⊆ F') : G.IsEdgeForest F := by
  rcases hF' with ⟨T, hT⟩
  exact ⟨T, hFF'.trans hT⟩
end SquareMaximality.Multigraph.LabeledMultigraph
