-- Prove2me | solution 1 for SquareMaximality.Multigraph.LabeledMultigraph.adjacencyMatrix_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:01:01.498079+00:00
-- url     : https://prove2.me/submissions/ba94014e-fea3-4d4e-84a4-00d2f0729c86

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
    G.adjacencyMatrix u v = G.adjacencyMultiplicity u v :=
  rfl
end SquareMaximality.Multigraph.LabeledMultigraph
