-- Prove2me | Definitions.hex_dd.hex_34.Def_SquareMaximality_Multigraph_Contraction
-- name    : SquareMaximality_Multigraph_Contraction
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T09:19:51.54929+00:00
-- url     : https://prove2.me/theorems/dd349a68-e2d8-5347-a00f-5c8c8aa86705
-- title:
--   Contraction
-- statement:
--   Definitions and structural lemmas for Contraction, from Jiechen Zhang (novou/square-maximality-palomar; see pinned Apache-2.0 LICENSE)'s pinned Square maximality for spanning trees of square-lattice graphs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/Contraction.lean

import Definitions.hex_98.hex_4e.Def_SquareMaximality_Multigraph_All
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
set_option autoImplicit true
set_option autoImplicit false
namespace SquareMaximality.Multigraph
namespace LabeledMultigraph
variable {V E Q : Type*} (G : LabeledMultigraph V E)
def mapVertices (q : V → Q) : LabeledMultigraph Q E where
  ends e := Sym2.map q (G.ends e)
def contractionMap (F : Finset E) :
    V → (G.simpleGraphOn (F : Set E)).ConnectedComponent :=
  (G.simpleGraphOn (F : Set E)).connectedComponentMk
def contractWithLoops (F : Finset E) :
    LabeledMultigraph (G.simpleGraphOn (F : Set E)).ConnectedComponent E :=
  G.mapVertices (G.contractionMap F)
def contract (F : Finset E) :
    LabeledMultigraph (G.simpleGraphOn (F : Set E)).ConnectedComponent
      (G.contractWithLoops F).NonLoopEdge :=
  (G.contractWithLoops F).deleteLoops
end LabeledMultigraph
end SquareMaximality.Multigraph


