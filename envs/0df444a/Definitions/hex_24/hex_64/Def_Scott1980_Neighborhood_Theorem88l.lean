-- Prove2me | Definitions.hex_24.hex_64.Def_Scott1980_Neighborhood_Theorem88l
-- name    : Scott1980_Neighborhood_Theorem88l
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T19:02:03.578235+00:00
-- url     : https://prove2.me/theorems/246420ac-de2c-57cd-8404-0b91deaad140
-- title:
--   Theorem88l
-- statement:
--   Definitions and structural lemmas for Theorem88l, from Lars Warren Ericson (catskillsresearch/scott1980; see pinned Apache-2.0 LICENSE, NOTICE, and formalization.yaml)'s pinned Scott 1981: Universality of the neighborhood system U (Theorem 8.8) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88l.lean

import Definitions.hex_ad.hex_77.Def_Scott1980_Neighborhood_Theorem88k
set_option autoImplicit true
namespace Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α} (P : ComputablePresentation V)
  (qChar cons : ℕ → ℕ)
variable {P qChar cons}
def D_inter (c₁ c₂ : ℕ) : ℕ := appendListCode c₁ c₂
variable (P qChar cons)
variable {P qChar cons}
end Scott1980.Neighborhood


