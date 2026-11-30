-- Prove2me | Definitions.hex_74.hex_44.Def_Scott1980_Neighborhood_Theorem88m
-- name    : Scott1980_Neighborhood_Theorem88m
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T21:51:59.712048+00:00
-- url     : https://prove2.me/theorems/74446599-7fc0-5153-acfb-d6f0f1457c60
-- title:
--   Theorem88m
-- statement:
--   Definitions and structural lemmas for Theorem88m, from Lars Warren Ericson (catskillsresearch/scott1980; see pinned Apache-2.0 LICENSE, NOTICE, and formalization.yaml)'s pinned Scott 1981: Universality of the neighborhood system U (Theorem 8.8) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88m.lean

import Definitions.hex_24.hex_64.Def_Scott1980_Neighborhood_Theorem88l
import Definitions.hex_9a.hex_88.Def_Scott1980_Neighborhood_UComputablePresentation
set_option autoImplicit true
namespace Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α}
end Scott1980.Neighborhood


