-- Prove2me | Definitions.hex_99.hex_a3.Def_Scott1980_Neighborhood_Exercise716
-- name    : Scott1980_Neighborhood_Exercise716
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T21:08:55.506138+00:00
-- url     : https://prove2.me/theorems/99a357eb-fc10-4254-a55b-7538dd25f706
-- title:
--   Exercise716
-- statement:
--   Definitions and structural lemmas for Exercise716, from Lars Warren Ericson (catskillsresearch/scott1980; see pinned Apache-2.0 LICENSE, NOTICE, and formalization.yaml)'s pinned Scott 1981: Universality of the neighborhood system U (Theorem 8.8) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise716.lean

import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Definitions.hex_f3.hex_d3.Def_Scott1980_Neighborhood_Table55
set_option autoImplicit true
namespace Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
  {V₂ : NeighborhoodSystem γ}
def curryStepCode (a e' : ℕ) : ℕ :=
  Nat.pair (Nat.pair (Nat.pair a e'.unpair.1) e'.unpair.2) 0 + 1
end Scott1980.Neighborhood


