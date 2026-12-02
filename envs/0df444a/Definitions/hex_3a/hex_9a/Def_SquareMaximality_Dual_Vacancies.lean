-- Prove2me | Definitions.hex_3a.hex_9a.Def_SquareMaximality_Dual_Vacancies
-- name    : SquareMaximality_Dual_Vacancies
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T09:21:44.433448+00:00
-- url     : https://prove2.me/theorems/3a9ae940-ad3d-5b71-9bf3-9af5474c546a
-- title:
--   Vacancies
-- statement:
--   Definitions and structural lemmas for Vacancies, from Jiechen Zhang (novou/square-maximality-palomar; see pinned Apache-2.0 LICENSE)'s pinned Square maximality for spanning trees of square-lattice graphs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Vacancies.lean

import Definitions.hex_59.hex_15.Def_SquareMaximality_Dual_Rectangle
import Definitions.hex_34.hex_67.Def_SquareMaximality_Boundary_King
set_option autoImplicit true
set_option autoImplicit false
namespace SquareMaximality
namespace Dual
open Multigraph
def finPoint {r s : ℕ} (p : Fin r × Fin s) : Boundary.LatticePoint :=
  (p.1.1, p.2.1)
def PrimalIncident {r s : ℕ} (p : Fin r × Fin s) : RectangleEdge r s → Prop
  | .horizontal e => p = horizontalPrimalLeft e ∨ p = horizontalPrimalRight e
  | .vertical e => p = verticalPrimalBottom e ∨ p = verticalPrimalTop e
noncomputable def vacancyDualEdges {r s : ℕ}
    (X : Finset (Fin r × Fin s)) : Finset (RectangleEdge r s) := by
  classical
  exact Finset.univ.filter fun e => ∃ p ∈ X, PrimalIncident p e
def dualEdgeGraph {r s : ℕ} (X : Finset (Fin r × Fin s)) :
    SimpleGraph (RectangleDualVertex r s) :=
  (rectangleDual r s).simpleGraphOn (vacancyDualEdges X : Set (RectangleEdge r s))
def dualEdgeCore {r s : ℕ} (X : Finset (Fin r × Fin s)) :
    SimpleGraph {v // v ∈ (dualEdgeGraph X).support} :=
  (dualEdgeGraph X).induce (dualEdgeGraph X).support
end Dual
end SquareMaximality


