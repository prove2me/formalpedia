-- Prove2me | Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
-- name    : Scott1980_Neighborhood_Definition72
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T18:56:55.106251+00:00
-- url     : https://prove2.me/theorems/476879e2-780d-5695-b4dc-6d80f2c4818d
-- title:
--   Definition72
-- statement:
--   Definitions and structural lemmas for Definition72, from Lars Warren Ericson (catskillsresearch/scott1980; see pinned Apache-2.0 LICENSE, NOTICE, and formalization.yaml)'s pinned Scott 1981: Universality of the neighborhood system U (Theorem 8.8) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition72.lean

import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
set_option autoImplicit true
namespace Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ : Type*}
def IsComputableMap {V : NeighborhoodSystem α} {W : NeighborhoodSystem β}
    (P : ComputablePresentation V) (Q : ComputablePresentation W) (f : ApproximableMap V W) : Prop :=
  REPred₂ (fun n m => f.rel (P.X n) (Q.X m))
def IsComputableElement {W : NeighborhoodSystem β} (Q : ComputablePresentation W)
    (y : W.Element) : Prop :=
  REPred (fun m => y.mem (Q.X m))
variable {V : NeighborhoodSystem α} {W : NeighborhoodSystem β}
end Scott1980.Neighborhood


