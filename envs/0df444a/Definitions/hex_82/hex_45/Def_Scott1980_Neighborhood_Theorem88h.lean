-- Prove2me | Definitions.hex_82.hex_45.Def_Scott1980_Neighborhood_Theorem88h
-- name    : Scott1980_Neighborhood_Theorem88h
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T18:57:22.897157+00:00
-- url     : https://prove2.me/theorems/82459652-8ac2-549e-87ba-ea29f47620a1
-- title:
--   Theorem88h
-- statement:
--   Definitions and structural lemmas for Theorem88h, from Lars Warren Ericson (catskillsresearch/scott1980; see pinned Apache-2.0 LICENSE, NOTICE, and formalization.yaml)'s pinned Scott 1981: Universality of the neighborhood system U (Theorem 8.8) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88h.lean

import Definitions.hex_ab.hex_ed.Def_Scott1980_Neighborhood_Theorem85
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
set_option autoImplicit true
namespace Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α}
def DiagFixed (P : ComputablePresentation V) (a : ApproximableMap V V) (n : ℕ) : Prop :=
  a.rel (P.X n) (P.X n)
end Scott1980.Neighborhood


