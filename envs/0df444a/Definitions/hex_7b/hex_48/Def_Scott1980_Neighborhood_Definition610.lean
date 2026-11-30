-- Prove2me | Definitions.hex_7b.hex_48.Def_Scott1980_Neighborhood_Definition610
-- name    : Scott1980_Neighborhood_Definition610
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T15:46:54.883542+00:00
-- url     : https://prove2.me/theorems/7b486386-1ded-424f-a347-49f497823320
-- title:
--   Definition610
-- statement:
--   Definitions and structural lemmas for Definition610, from Lars Warren Ericson (catskillsresearch/scott1980; see pinned Apache-2.0 LICENSE, NOTICE, and formalization.yaml)'s pinned Scott 1981: Universality of the neighborhood system U (Theorem 8.8) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition610.lean

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
set_option autoImplicit true
namespace Scott1980.Neighborhood
variable {α : Type*}
structure Subsystem (D E : NeighborhoodSystem α) : Prop where
  /-- `D` and `E` are systems over the same set of tokens `Δ`. -/
  master_eq : D.master = E.master
  /-- `D ⊆ E`: every neighbourhood of `D` is a neighbourhood of `E`. -/
  sub : ∀ {X : Set α}, D.mem X → E.mem X
  /-- Consistency in `D` is the same as in `E`: if `X, Y ∈ D` and `X ∩ Y ∈ E`, then `X ∩ Y ∈ D`. -/
  inter_closed : ∀ {X Y : Set α}, D.mem X → D.mem Y → E.mem (X ∩ Y) → D.mem (X ∩ Y)
@[inherit_doc] infix:50 " ◁ " => Subsystem
namespace Subsystem
end Subsystem
end Scott1980.Neighborhood


