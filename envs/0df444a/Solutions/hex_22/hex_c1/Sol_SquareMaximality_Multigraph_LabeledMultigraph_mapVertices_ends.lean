-- Prove2me | solution 1 for SquareMaximality.Multigraph.LabeledMultigraph.mapVertices_ends
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:20:30.33918+00:00
-- url     : https://prove2.me/submissions/0f97582e-bec2-45df-a87a-743cdf56c5a9

import Definitions.hex_98.hex_4e.Def_SquareMaximality_Multigraph_All
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Definitions.hex_dd.hex_34.Def_SquareMaximality_Multigraph_Contraction

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality SquareMaximality.Multigraph
open SquareMaximality.Multigraph.LabeledMultigraph
variable {V E Q : Type*} (G : LabeledMultigraph V E)
namespace SquareMaximality.Multigraph.LabeledMultigraph
theorem _root_.solution (q : V → Q) (e : E) :
    (G.mapVertices q).ends e = Sym2.map q (G.ends e) :=
  rfl
end SquareMaximality.Multigraph.LabeledMultigraph
