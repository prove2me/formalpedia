-- Prove2me | solution 1 for SquareMaximality.Multigraph.LabeledMultigraph.reducedLaplacian_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:01:42.385283+00:00
-- url     : https://prove2.me/submissions/3dcff45e-55a6-4aef-a1b8-a564ed42e5cc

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
theorem _root_.solution (R : Type*) [CommRing R] [Fintype V] [Finite E]
    (root : V) (u v : AwayFrom root) :
    G.reducedLaplacian R root u v = G.laplacian R u.1 v.1 :=
  rfl
end SquareMaximality.Multigraph.LabeledMultigraph
