-- Prove2me | solution 1 for SquareMaximality.Multigraph.LabeledMultigraph.edgeMultiplicity_comm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:02:42.127421+00:00
-- url     : https://prove2.me/submissions/2f19173e-be1e-48ed-98a2-794823a309ba

import Definitions.hex_a0.hex_7e.Def_SquareMaximality_Multigraph_Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Definitions.hex_40.hex_6c.Def_SquareMaximality_Multigraph_Laplacian

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Multigraph
open SquareMaximality.Multigraph.LabeledMultigraph
open scoped Matrix
variable {V E : Type*} (G : LabeledMultigraph V E)
attribute [local instance] SquareMaximality.Multigraph.LabeledMultigraph.laplacianDecidableEqVertex
namespace SquareMaximality.Multigraph.LabeledMultigraph
theorem _root_.solution [Finite E] (u v : V) :
    G.edgeMultiplicity u v = G.edgeMultiplicity v u := by
  unfold edgeMultiplicity
  exact Nat.card_congr (G.linkEdgeSwapEquiv u v)
end SquareMaximality.Multigraph.LabeledMultigraph
