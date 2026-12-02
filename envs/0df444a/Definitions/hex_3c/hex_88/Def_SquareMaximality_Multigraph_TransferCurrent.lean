-- Prove2me | Definitions.hex_3c.hex_88.Def_SquareMaximality_Multigraph_TransferCurrent
-- name    : SquareMaximality_Multigraph_TransferCurrent
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T09:22:26.54583+00:00
-- url     : https://prove2.me/theorems/3c883497-1839-50b5-b084-012b0b0812fe
-- title:
--   Transfer Current
-- statement:
--   Definitions and structural lemmas for Transfer Current, from Jiechen Zhang (novou/square-maximality-palomar; see pinned Apache-2.0 LICENSE)'s pinned Square maximality for spanning trees of square-lattice graphs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Multigraph/TransferCurrent.lean

import Definitions.hex_f4.hex_c3.Def_SquareMaximality_Multigraph_HadamardFischer
set_option autoImplicit true
set_option autoImplicit false
namespace SquareMaximality
namespace Multigraph
open scoped BigOperators Matrix
namespace LabeledMultigraph
variable {V E : Type*} (G : LabeledMultigraph V E)
variable [Fintype V] [Fintype E]
structure TransferCurrentDeterminantInput : Type _ where
  transferFactor : Matrix V E ℝ
  forestPrincipalMinor : ∀ (F : Finset E), G.IsEdgeForest F →
    G.containmentRatio F =
      HadamardFischer.principalDet
        (transferFactorᴴ * transferFactor) F
namespace TransferCurrentDeterminantInput
variable {G}
end TransferCurrentDeterminantInput
end LabeledMultigraph
end Multigraph
end SquareMaximality


