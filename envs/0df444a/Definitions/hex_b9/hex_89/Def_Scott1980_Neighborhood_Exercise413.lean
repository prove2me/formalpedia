-- Prove2me | Definitions.hex_b9.hex_89.Def_Scott1980_Neighborhood_Exercise413
-- name    : Scott1980_Neighborhood_Exercise413
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T08:46:00.728039+00:00
-- url     : https://prove2.me/theorems/b989183a-c786-5a01-8dd9-3096248a6644
-- title:
--   Exercise413
-- statement:
--   Definitions and structural lemmas for Exercise413, from Lars Warren Ericson (catskillsresearch/scott1980; see pinned Apache-2.0 LICENSE, NOTICE, and formalization.yaml)'s pinned Scott 1981: Universality of the neighborhood system U (Theorem 8.8) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise413.lean

import Definitions.hex_64.hex_f6.Def_Scott1980_Neighborhood_Exercise118
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
set_option autoImplicit true
namespace Scott1980.Neighborhood
open NeighborhoodSystem
variable {α : Type*} {V : NeighborhoodSystem α}
namespace NeighborhoodSystem
def preFix (f : V.Element → V.Element) : Set V.Element := {x | f x ≤ x}
def monoFix (f : V.Element → V.Element) {a : V.Element} (ha : f a ≤ a) : V.Element :=
  V.sInf (preFix f) ⟨a, ha⟩
end NeighborhoodSystem
end Scott1980.Neighborhood


