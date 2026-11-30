-- Prove2me | Definitions.hex_ad.hex_77.Def_Scott1980_Neighborhood_Theorem88k
-- name    : Scott1980_Neighborhood_Theorem88k
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T19:01:37.225241+00:00
-- url     : https://prove2.me/theorems/ad77db39-39e5-43de-998c-3ba01881eabd
-- title:
--   Theorem88k
-- statement:
--   Definitions and structural lemmas for Theorem88k, from Lars Warren Ericson (catskillsresearch/scott1980; see pinned Apache-2.0 LICENSE, NOTICE, and formalization.yaml)'s pinned Scott 1981: Universality of the neighborhood system U (Theorem 8.8) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88k.lean

import Definitions.hex_e2.hex_71.Def_Scott1980_Neighborhood_Theorem88j
set_option autoImplicit true
namespace Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α} (P : ComputablePresentation V)
  (qChar cons : ℕ → ℕ)
variable {P qChar cons}
variable (P qChar cons)
end Scott1980.Neighborhood


