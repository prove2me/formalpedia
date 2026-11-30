-- Prove2me | Definitions.hex_e2.hex_71.Def_Scott1980_Neighborhood_Theorem88j
-- name    : Scott1980_Neighborhood_Theorem88j
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T18:59:59.701723+00:00
-- url     : https://prove2.me/theorems/e271a7cf-de14-5480-8215-2b60718050d5
-- title:
--   Theorem88j
-- statement:
--   Definitions and structural lemmas for Theorem88j, from Lars Warren Ericson (catskillsresearch/scott1980; see pinned Apache-2.0 LICENSE, NOTICE, and formalization.yaml)'s pinned Scott 1981: Universality of the neighborhood system U (Theorem 8.8) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88j.lean

import Definitions.hex_56.hex_14.Def_Scott1980_Neighborhood_Theorem88i
set_option autoImplicit true
namespace Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α} (P : ComputablePresentation V)
  (qChar cons : ℕ → ℕ)
def D_X (c : ℕ) : Set α := P.X (myFoldCode P qChar cons c)
variable {P qChar cons}
end Scott1980.Neighborhood


