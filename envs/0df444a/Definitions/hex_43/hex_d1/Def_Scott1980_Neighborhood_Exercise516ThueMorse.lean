-- Prove2me | Definitions.hex_43.hex_d1.Def_Scott1980_Neighborhood_Exercise516ThueMorse
-- name    : Scott1980_Neighborhood_Exercise516ThueMorse
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T10:20:45.792175+00:00
-- url     : https://prove2.me/theorems/43d1d21d-3592-549d-ac56-971cccdf7f4d
-- title:
--   Exercise516 Thue Morse
-- statement:
--   Definitions and structural lemmas for Exercise516 Thue Morse, from Lars Warren Ericson (catskillsresearch/scott1980; see pinned Apache-2.0 LICENSE, NOTICE, and formalization.yaml)'s pinned Scott 1981: Universality of the neighborhood system U (Theorem 8.8) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516ThueMorse.lean

import Definitions.hex_7e.hex_00.Def_Scott1980_Neighborhood_Exercise516
import Mathlib.Data.Nat.Bits
set_option autoImplicit true
namespace Scott1980.Neighborhood.Exercise516
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap ExampleB Example44 Exercise419
def expand : Str → Str
  | [] => []
  | b :: σ => b :: (!b) :: expand σ
def tmOp : ApproximableMap C C :=
  (consMap false).comp (mergeMap.comp (paired negMap tailMap))
def tm (n : ℕ) : Bool := (Nat.bits n).foldr xor false
def tmList (n : ℕ) : Str := (List.range n).map tm
def tElt : C.Element := tmOp.fixElement
end Scott1980.Neighborhood.Exercise516


