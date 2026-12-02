-- Prove2me | Definitions.hex_30.hex_be.Def_SquareMaximality_Boundary_Encoding
-- name    : SquareMaximality_Boundary_Encoding
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T09:11:42.967627+00:00
-- url     : https://prove2.me/theorems/30bee1eb-6c9f-5b2c-aef4-4c5f6d55d643
-- title:
--   Encoding
-- statement:
--   Definitions and structural lemmas for Encoding, from Jiechen Zhang (novou/square-maximality-palomar; see pinned Apache-2.0 LICENSE)'s pinned Square maximality for spanning trees of square-lattice graphs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Encoding.lean

import Definitions.hex_a9.hex_05.Def_SquareMaximality_Boundary_Windows2D
import Definitions.hex_cf.hex_89.Def_SquareMaximality_Boundary_Degenerate
set_option autoImplicit true
set_option autoImplicit false
namespace SquareMaximality
namespace Boundary
def ofNatPoint (z : LatticePoint) : Point := ((z.1 : ℤ), (z.2 : ℤ))
def encodedVacancies (R S : ℕ) (A : Finset Point) : Finset LatticePoint :=
  (grid R S).filter fun z => ofNatPoint z ∉ A
end Boundary
end SquareMaximality


