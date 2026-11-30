-- Prove2me | Definitions.hex_d4.hex_31.Def_Scott1980_Neighborhood_Exercise516Overlap
-- name    : Scott1980_Neighborhood_Exercise516Overlap
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T10:27:11.700363+00:00
-- url     : https://prove2.me/theorems/d4313c69-dce8-506b-9cb1-b0b31a3be764
-- title:
--   Exercise516 Overlap
-- statement:
--   Definitions and structural lemmas for Exercise516 Overlap, from Lars Warren Ericson (catskillsresearch/scott1980; see pinned Apache-2.0 LICENSE, NOTICE, and formalization.yaml)'s pinned Scott 1981: Universality of the neighborhood system U (Theorem 8.8) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516Overlap.lean

import Definitions.hex_43.hex_d1.Def_Scott1980_Neighborhood_Exercise516ThueMorse
set_option autoImplicit true
namespace Scott1980.Neighborhood.Exercise516
open Scott1980.Neighborhood
def Overlap (i p : ℕ) : Prop := 1 ≤ p ∧ ∀ k, k ≤ p → tm (i + k) = tm (i + p + k)
open Example44 ExampleB NeighborhoodSystem
end Scott1980.Neighborhood.Exercise516


