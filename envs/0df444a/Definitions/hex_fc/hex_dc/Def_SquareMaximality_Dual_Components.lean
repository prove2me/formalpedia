-- Prove2me | Definitions.hex_fc.hex_dc.Def_SquareMaximality_Dual_Components
-- name    : SquareMaximality_Dual_Components
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T09:28:22.068942+00:00
-- url     : https://prove2.me/theorems/fcdcebd5-9d30-553c-a604-07c2d98db3c4
-- title:
--   Components
-- statement:
--   Definitions and structural lemmas for Components, from Jiechen Zhang (novou/square-maximality-palomar; see pinned Apache-2.0 LICENSE)'s pinned Square maximality for spanning trees of square-lattice graphs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Components.lean

import Definitions.hex_2e.hex_82.Def_SquareMaximality_Dual_Encoding
import Definitions.hex_4a.hex_a5.Def_SquareMaximality_Boundary_Canonical
import Definitions.hex_cd.hex_27.Def_SquareMaximality_Multigraph_Events
import Theorems.hex_97.hex_f1.Thm_SquareMaximality_Boundary_boundaryVacancies_subset
import Theorems.hex_68.hex_0a.Thm_SquareMaximality_Boundary_interiorComponent_subset_interiorVacancies
import Theorems.hex_7a.hex_24.Thm_SquareMaximality_Boundary_interiorVacancies_subset

set_option autoImplicit true
set_option autoImplicit false
namespace SquareMaximality
namespace Dual
open Multigraph
theorem boundary_subset_grid (R S : ℕ) (A : Finset Point) :
    Boundary.boundaryVacancies R S (Boundary.canonicalVacancies R S A) ⊆
      Boundary.grid R S :=
  (Boundary.boundaryVacancies_subset R S _).trans
    (encodedVacancies_subset_grid R S A)
theorem canonicalInterior_subset_grid (R S : ℕ) (A : Finset Point)
    (i : Fin (Boundary.canonicalInteriorCount R S A)) :
    Boundary.interiorComponent R S (Boundary.canonicalVacancies R S A)
        ((Boundary.canonicalInteriorEquiv R S A).symm i) ⊆
      Boundary.grid R S :=
  (Boundary.interiorComponent_subset_interiorVacancies R S _ _).trans
    ((Boundary.interiorVacancies_subset R S _).trans
      (encodedVacancies_subset_grid R S A))
noncomputable def canonicalBoundaryPrimal (R S : ℕ) (A : Finset Point) :
    Finset (Fin (R + 1) × Fin (S + 1)) :=
  toPrimalVertices R S
    (Boundary.boundaryVacancies R S (Boundary.canonicalVacancies R S A))
    (boundary_subset_grid R S A)
noncomputable def canonicalInteriorPrimal (R S : ℕ) (A : Finset Point)
    (i : Fin (Boundary.canonicalInteriorCount R S A)) :
    Finset (Fin (R + 1) × Fin (S + 1)) :=
  toPrimalVertices R S
    (Boundary.interiorComponent R S (Boundary.canonicalVacancies R S A)
      ((Boundary.canonicalInteriorEquiv R S A).symm i))
    (canonicalInterior_subset_grid R S A i)
noncomputable def canonicalDualEdgeBlock (R S : ℕ) (A : Finset Point) :
    Option (Fin (Boundary.canonicalInteriorCount R S A)) →
      Finset (RectangleEdge (R + 1) (S + 1))
  | none => vacancyDualEdges (canonicalBoundaryPrimal R S A)
  | some i => vacancyDualEdges (canonicalInteriorPrimal R S A i)
end Dual
end SquareMaximality


