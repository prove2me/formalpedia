-- Prove2me | solution 1 for SquareMaximality.Multigraph.LabeledMultigraph.containmentCount_eq_spanningTreeCount_contract
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:30:37.541358+00:00
-- url     : https://prove2.me/submissions/b2da9c05-5a89-4a7a-8637-1edb7b7f56f4

import Definitions.hex_dd.hex_34.Def_SquareMaximality_Multigraph_Contraction
import Definitions.hex_cd.hex_27.Def_SquareMaximality_Multigraph_Events
import Definitions.hex_b2.hex_69.Def_SquareMaximality_Multigraph_ContractionTrees
import Theorems.hex_c7.hex_86.Thm_SquareMaximality_Multigraph_LabeledMultigraph_containmentCount_eq_natCard

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Multigraph
open SquareMaximality.Multigraph.LabeledMultigraph
variable {V E : Type*} (G : LabeledMultigraph V E)
attribute [local instance] SquareMaximality.Multigraph.LabeledMultigraph.contractionTreesDecidableEqEdge
attribute [local instance] SquareMaximality.Multigraph.LabeledMultigraph.contractionTreesDecidableEqVertex
namespace SquareMaximality.Multigraph.LabeledMultigraph
theorem _root_.solution
    [Fintype V] [Fintype E] {F : Finset E} (hF : G.IsEdgeForest F) :
    G.containmentCount F = (G.contract F).spanningTreeCount := by
  calc
    G.containmentCount F = Nat.card {T : G.SpanningTree // F ⊆ T.1} :=
      G.containmentCount_eq_natCard F
    _ = Nat.card (G.contract F).SpanningTree :=
      Nat.card_congr (G.contractionSpanningTreeEquiv hF)
    _ = (G.contract F).spanningTreeCount := rfl
end SquareMaximality.Multigraph.LabeledMultigraph
