-- Prove2me | Definitions.hex_3a.hex_02.Def_Scott1980_Neighborhood_Definition83
-- name    : Scott1980_Neighborhood_Definition83
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T10:08:55.054843+00:00
-- url     : https://prove2.me/theorems/3a021084-afcb-501a-983f-521146dac6b2
-- title:
--   Definition83
-- statement:
--   Definitions and structural lemmas for Definition83, from Lars Warren Ericson (catskillsresearch/scott1980; see pinned Apache-2.0 LICENSE, NOTICE, and formalization.yaml)'s pinned Scott 1981: Universality of the neighborhood system U (Theorem 8.8) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition83.lean

import Definitions.hex_69.hex_08.Def_Scott1980_Neighborhood_Proposition82
set_option autoImplicit true
namespace Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
universe u
variable {α : Type u} {D E : NeighborhoodSystem α}
def IsProjection (a : ApproximableMap E E) : Prop := IsRetraction a ∧ a ≤ idMap E
def IsFinitary (a : ApproximableMap E E) : Prop :=
  ∃ (β : Type u) (F : NeighborhoodSystem β),
    Nonempty ({y : E.Element // a.toElementMap y = y} ≃o F.Element)
def IsFinitaryProjection (a : ApproximableMap E E) : Prop := IsProjection a ∧ IsFinitary a
namespace Subsystem
variable {h : D ◁ E}
end Subsystem
end Scott1980.Neighborhood


