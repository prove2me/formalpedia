-- Prove2me | solution 1 for SquareMaximality.Multigraph.LabeledMultigraph.deleteLoops_edgeMultiplicity_of_ne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:02:56.388503+00:00
-- url     : https://prove2.me/submissions/6cc02171-05f0-4f2f-a4b7-cc4edb4ba064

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
theorem _root_.solution [Finite E] {u v : V} (h : u ≠ v) :
    G.deleteLoops.edgeMultiplicity u v = G.edgeMultiplicity u v := by
  unfold edgeMultiplicity
  exact Nat.card_congr (G.deleteLoopsLinkEquiv h)
end SquareMaximality.Multigraph.LabeledMultigraph
