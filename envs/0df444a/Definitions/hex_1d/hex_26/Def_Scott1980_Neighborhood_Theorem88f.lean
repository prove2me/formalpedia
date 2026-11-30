-- Prove2me | Definitions.hex_1d.hex_26.Def_Scott1980_Neighborhood_Theorem88f
-- name    : Scott1980_Neighborhood_Theorem88f
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T22:20:57.234965+00:00
-- url     : https://prove2.me/theorems/1d26aae5-75dd-5904-bb92-8d3ce6b7f76c
-- title:
--   Theorem88f
-- statement:
--   Definitions and structural lemmas for Theorem88f, from Lars Warren Ericson (catskillsresearch/scott1980; see pinned Apache-2.0 LICENSE, NOTICE, and formalization.yaml)'s pinned Scott 1981: Universality of the neighborhood system U (Theorem 8.8) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88f.lean

import Definitions.hex_e0.hex_36.Def_Scott1980_Neighborhood_Theorem88e
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_82.hex_d6.Def_Scott1980_Neighborhood_Proposition612
set_option autoImplicit true
namespace Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
end Scott1980.Neighborhood


