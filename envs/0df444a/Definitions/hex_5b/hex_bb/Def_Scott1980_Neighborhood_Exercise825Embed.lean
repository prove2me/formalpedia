-- Prove2me | Definitions.hex_5b.hex_bb.Def_Scott1980_Neighborhood_Exercise825Embed
-- name    : Scott1980_Neighborhood_Exercise825Embed
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T18:08:07.062883+00:00
-- url     : https://prove2.me/theorems/5bbb9c05-cb49-538e-a717-cc2395529eca
-- title:
--   Exercise825 Embed
-- statement:
--   Definitions and structural lemmas for Exercise825 Embed, from Lars Warren Ericson (catskillsresearch/scott1980; see pinned Apache-2.0 LICENSE, NOTICE, and formalization.yaml)'s pinned Scott 1981: Universality of the neighborhood system U (Theorem 8.8) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise825Embed.lean

import Definitions.hex_c6.hex_18.Def_Scott1980_Neighborhood_Exercise511
import Definitions.hex_2f.hex_4d.Def_Scott1980_Neighborhood_Exercise618
import Definitions.hex_9a.hex_3a.Def_Scott1980_Neighborhood_Lemma615
set_option autoImplicit true
namespace Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise511
variable {α : Type*} (V : NeighborhoodSystem α)
def embedIntoPow : ApproximableMap V (iterSys V) :=
  (push V).comp (paired (idMap V) (constMap V (iterSys V).bot))
end Scott1980.Neighborhood


