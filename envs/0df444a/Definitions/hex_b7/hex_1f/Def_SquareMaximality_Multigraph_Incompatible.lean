-- Prove2me | Definitions.hex_b7.hex_1f.Def_SquareMaximality_Multigraph_Incompatible
-- name    : SquareMaximality_Multigraph_Incompatible
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T09:20:21.619299+00:00
-- url     : https://prove2.me/theorems/b71f9b20-bdd1-55b0-9616-51f1c0ecaa61
-- title:
--   Incompatible
-- statement:
--   Definitions and structural lemmas for Incompatible, from Jiechen Zhang (novou/square-maximality-palomar; see pinned Apache-2.0 LICENSE)'s pinned Square maximality for spanning trees of square-lattice graphs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/Incompatible.lean

import Definitions.hex_cd.hex_27.Def_SquareMaximality_Multigraph_Events
import Mathlib.Algebra.BigOperators.Field
set_option autoImplicit true
set_option autoImplicit false
namespace SquareMaximality.Multigraph
namespace LabeledMultigraph
variable {V E ι : Type*} (G : LabeledMultigraph V E)
variable [Fintype V] [Fintype E] [Fintype ι]
noncomputable local instance incompatibleDecidableEqEdge : DecidableEq E := Classical.decEq E
def PairwiseIncompatible (F : ι → Finset E) : Prop :=
  Pairwise fun i j => ¬G.IsEdgeForest (F i ∪ F j)
end LabeledMultigraph
end SquareMaximality.Multigraph


