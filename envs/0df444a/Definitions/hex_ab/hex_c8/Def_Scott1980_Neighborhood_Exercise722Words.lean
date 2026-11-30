-- Prove2me | Definitions.hex_ab.hex_c8.Def_Scott1980_Neighborhood_Exercise722Words
-- name    : Scott1980_Neighborhood_Exercise722Words
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T09:08:27.887956+00:00
-- url     : https://prove2.me/theorems/abc8d487-66ad-5af5-9438-7939b41bb515
-- title:
--   Exercise722 Words
-- statement:
--   Definitions and structural lemmas for Exercise722 Words, from Lars Warren Ericson (catskillsresearch/scott1980; see pinned Apache-2.0 LICENSE, NOTICE, and formalization.yaml)'s pinned Scott 1981: Universality of the neighborhood system U (Theorem 8.8) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722Words.lean

import Definitions.hex_70.hex_0a.Def_Scott1980_Neighborhood_Exercise722Regular
set_option autoImplicit true
namespace Scott1980.Neighborhood
namespace Exercise722
def wordsUpTo : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 =>
    (wordsUpTo n) ++ (wordsUpTo n).flatMap fun w => [[false] ++ w, [true] ++ w]
def anyMatchesB (e : SExpr) (ws : List (List Bool)) : Bool := ws.any (matchesB e)
end Exercise722
end Scott1980.Neighborhood


