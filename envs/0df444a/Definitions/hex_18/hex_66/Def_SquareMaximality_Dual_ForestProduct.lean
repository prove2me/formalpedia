-- Prove2me | Definitions.hex_18.hex_66.Def_SquareMaximality_Dual_ForestProduct
-- name    : SquareMaximality_Dual_ForestProduct
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T09:29:14.132645+00:00
-- url     : https://prove2.me/theorems/1866c116-e7b0-5139-9ff1-fdd73f25ad52
-- title:
--   Forest Product
-- statement:
--   Definitions and structural lemmas for Forest Product, from Jiechen Zhang (novou/square-maximality-palomar; see pinned Apache-2.0 LICENSE)'s pinned Square maximality for spanning trees of square-lattice graphs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/ForestProduct.lean

import Definitions.hex_fc.hex_dc.Def_SquareMaximality_Dual_Components
import Definitions.hex_b2.hex_69.Def_SquareMaximality_Multigraph_ContractionTrees
import Definitions.hex_35.hex_53.Def_SquareMaximality_Boundary_Assembly
set_option autoImplicit true
set_option autoImplicit false
namespace SquareMaximality
namespace Dual
open Multigraph
structure CanonicalForestEvents (A : Finset Point) (R S : ℕ) where
  block : Option (Fin (Boundary.canonicalInteriorCount R S A)) →
    Finset (RectangleEdge (R + 1) (S + 1))
  block_subset : ∀ i, block i ⊆ canonicalDualEdgeBlock R S A i
  unionForest : (rectangleDual (R + 1) (S + 1)).IsEdgeForest
    (Multigraph.LabeledMultigraph.unionEdgeBlocks block)
  ambientPositive : 0 < (rectangleDual (R + 1) (S + 1)).spanningTreeCount
  wholeEvent :
    (rectangleDual (R + 1) (S + 1)).containmentRatio
        (Multigraph.LabeledMultigraph.unionEdgeBlocks block) =
      (tau A : ℝ) / (tauRect (R + 1) (S + 1) : ℝ)
  boundaryEvent :
    (rectangleDual (R + 1) (S + 1)).containmentRatio (block none) =
      (tau (rectangle 0 0 (R + 1) (S + 1) \
        Boundary.canonicalBoundary R S A) : ℝ) /
      (tauRect (R + 1) (S + 1) : ℝ)
  interiorEvent : ∀ i,
    (rectangleDual (R + 1) (S + 1)).containmentRatio (block (some i)) =
      (tau (rectangle 0 0 (R + 1) (S + 1) \
        Boundary.canonicalInterior R S A i) : ℝ) /
      (tauRect (R + 1) (S + 1) : ℝ)
namespace CanonicalForestEvents
variable {A : Finset Point} {R S : ℕ}
end CanonicalForestEvents
structure CanonicalFactorBounds (κ : ℝ) (A : Finset Point) (R S : ℕ) : Prop where
  boundary :
    Real.log (tau (rectangle 0 0 (R + 1) (S + 1) \
        Boundary.canonicalBoundary R S A) : ℝ) -
      Real.log (tauRect (R + 1) (S + 1) : ℝ) ≤
        -κ * (Boundary.canonicalBoundary R S A).card
  interior : ∀ i,
    Real.log (tau (rectangle 0 0 (R + 1) (S + 1) \
        Boundary.canonicalInterior R S A i) : ℝ) -
      Real.log (tauRect (R + 1) (S + 1) : ℝ) ≤
        -κ * (Boundary.canonicalInterior R S A i).card
end Dual
end SquareMaximality


