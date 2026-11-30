-- Prove2me | Definitions.hex_65.hex_ab.Def_Scott1980_Neighborhood_Exercise412
-- name    : Scott1980_Neighborhood_Exercise412
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T16:11:34.433627+00:00
-- url     : https://prove2.me/theorems/65abb21b-6a97-5e18-a87c-a0d4f6eeb804
-- title:
--   Exercise412
-- statement:
--   Definitions and structural lemmas for Exercise412, from Lars Warren Ericson (catskillsresearch/scott1980; see pinned Apache-2.0 LICENSE, NOTICE, and formalization.yaml)'s pinned Scott 1981: Universality of the neighborhood system U (Theorem 8.8) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise412.lean

import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
import Definitions.hex_ee.hex_59.Def_Scott1980_Neighborhood_Example12
set_option autoImplicit true
namespace Scott1980.Neighborhood.Exercise412
open NeighborhoodSystem ApproximableMap Example12 Example12.neighborhoodSystem
abbrev T : NeighborhoodSystem Example12.Token := Example12.neighborhoodSystem
end Scott1980.Neighborhood.Exercise412


