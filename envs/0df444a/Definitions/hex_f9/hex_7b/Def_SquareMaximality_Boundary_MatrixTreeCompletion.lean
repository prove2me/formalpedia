-- Prove2me | Definitions.hex_f9.hex_7b.Def_SquareMaximality_Boundary_MatrixTreeCompletion
-- name    : SquareMaximality_Boundary_MatrixTreeCompletion
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T15:15:09.724936+00:00
-- url     : https://prove2.me/theorems/f97bad5b-6488-5f57-b344-5b11f4d4d597
-- title:
--   Matrix Tree Completion
-- statement:
--   Definitions and structural lemmas for Matrix Tree Completion, from Jiechen Zhang (novou/square-maximality-palomar; see pinned Apache-2.0 LICENSE)'s pinned Square maximality for spanning trees of square-lattice graphs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/MatrixTreeCompletion.lean

import Definitions.hex_cc.hex_42.Def_SquareMaximality_Boundary_Completion
import Definitions.hex_82.hex_34.Def_SquareMaximality_Dual_ForestEventsConstruction
import Definitions.hex_83.hex_99.Def_SquareMaximality_Dual_PlanarComplement
import Definitions.hex_2e.hex_c0.Def_SquareMaximality_Dual_CanonicalVacancyDeletion
import Definitions.hex_b8.hex_b7.Def_SquareMaximality_Dual_TappRayleigh
import Definitions.hex_0a.hex_74.Def_SquareMaximality_ClosedWalk_EntropySeries
set_option autoImplicit true
set_option autoImplicit false
namespace SquareMaximality
namespace Boundary
def CanonicalVacancyDeletionInput : Prop :=
  ∀ {A : Finset Point} {R S : ℕ},
    1 ≤ R → 1 ≤ S →
    (inducedGrid A).Connected →
    IsRectHull A 0 0 (R + 1) (S + 1) →
    Nonempty (Dual.CanonicalVacancyDeletionTreeEquivs A R S)
end Boundary
end SquareMaximality


