-- Prove2me | Definitions.hex_4b.hex_68.Def_SquareMaximality_Boundary_SeriesCharging
-- name    : SquareMaximality_Boundary_SeriesCharging
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T11:39:36.519347+00:00
-- url     : https://prove2.me/theorems/4b682366-d3a8-56c1-bdd0-ff1256b20939
-- title:
--   Series Charging
-- statement:
--   Definitions and structural lemmas for Series Charging, from Jiechen Zhang (novou/square-maximality-palomar; see pinned Apache-2.0 LICENSE)'s pinned Square maximality for spanning trees of square-lattice graphs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/SeriesCharging.lean

import Definitions.hex_d6.hex_fd.Def_SquareMaximality_Boundary_WalkCharging
import Definitions.hex_23.hex_e4.Def_SquareMaximality_ClosedWalk_Symmetry
set_option autoImplicit true
set_option autoImplicit false
namespace SquareMaximality
namespace Boundary
open ClosedWalk
def closedPlacementCount (R S : ℕ) (V : Finset LatticePoint) (n : ℕ) : ℕ :=
  ∑ ω ∈ closedWords n, (walkMeetingStarts R S V ω).card
end Boundary
end SquareMaximality


