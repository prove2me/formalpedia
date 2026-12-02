-- Prove2me | Definitions.hex_de.hex_ff.Def_SquareMaximality_Dual_InteriorFactor
-- name    : SquareMaximality_Dual_InteriorFactor
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T09:33:11.537281+00:00
-- url     : https://prove2.me/theorems/deffef5b-9366-5a82-bbc4-ddbf12809a94
-- title:
--   Interior Factor
-- statement:
--   Definitions and structural lemmas for Interior Factor, from Jiechen Zhang (novou/square-maximality-palomar; see pinned Apache-2.0 LICENSE)'s pinned Square maximality for spanning trees of square-lattice graphs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/InteriorFactor.lean

import Definitions.hex_18.hex_66.Def_SquareMaximality_Dual_ForestProduct
import Definitions.hex_b7.hex_1f.Def_SquareMaximality_Multigraph_Incompatible
import Theorems.hex_8f.hex_41.Thm_SquareMaximality_Dual_CanonicalForestEvents_blockForest

set_option autoImplicit true
set_option autoImplicit false
namespace SquareMaximality
namespace Dual
open Multigraph
structure CanonicalInteriorEventCertificate
    (κ : ℝ) (A : Finset Point) (R S : ℕ)
    (i : Fin (Boundary.canonicalInteriorCount R S A)) : Type where
  eventCount : ℕ
  block : Fin eventCount → Finset (RectangleEdge (R + 1) (S + 1))
  ambientPositive :
    0 < (rectangleDual (R + 1) (S + 1)).spanningTreeCount
  blockForest : ∀ j,
    (rectangleDual (R + 1) (S + 1)).IsEdgeForest (block j)
  incompatible :
    (rectangleDual (R + 1) (S + 1)).PairwiseIncompatible block
  eventRatio : ∀ j,
    (rectangleDual (R + 1) (S + 1)).containmentRatio (block j) =
      (tau (rectangle 0 0 (R + 1) (S + 1) \
        Boundary.canonicalInterior R S A i) : ℝ) /
      (tauRect (R + 1) (S + 1) : ℝ)
  exponentialMultiplicity :
    Real.exp (κ * (Boundary.canonicalInterior R S A i).card) ≤ eventCount
namespace CanonicalInteriorEventCertificate
variable {κ : ℝ} {A : Finset Point} {R S : ℕ}
variable {i : Fin (Boundary.canonicalInteriorCount R S A)}
end CanonicalInteriorEventCertificate
end Dual
end SquareMaximality


