-- Prove2me | Definitions.hex_6f.hex_07.Def_Scott1980_Neighborhood_Exercise820
-- name    : Scott1980_Neighborhood_Exercise820
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T22:31:19.622769+00:00
-- url     : https://prove2.me/theorems/6f071568-90b2-5c82-ac53-223d81394726
-- title:
--   Exercise820
-- statement:
--   Definitions and structural lemmas for Exercise820, from Lars Warren Ericson (catskillsresearch/scott1980; see pinned Apache-2.0 LICENSE, NOTICE, and formalization.yaml)'s pinned Scott 1981: Universality of the neighborhood system U (Theorem 8.8) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise820.lean

import Definitions.hex_db.hex_fe.Def_Scott1980_Neighborhood_Exercise817
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Theorems.hex_18.hex_f1.Thm_Domain_Recursive_REPred_comp
import Theorems.hex_32.hex_59.Thm_Domain_Recursive_RecDecidable_comp
import Theorems.hex_40.hex_3d.Thm_Scott1980_Neighborhood_Isomorphic_prod

set_option autoImplicit true
namespace Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
universe u v
section Prod
variable {α : Type u} {β : Type v} (A : NeighborhoodSystem α) (B : NeighborhoodSystem β)
noncomputable def embedFst : ApproximableMap A (prod A B) := paired (idMap A) (constMap A B.bot)
noncomputable def embedSnd : ApproximableMap B (prod A B) := paired (constMap B A.bot) (idMap B)
end Prod
section FunSpace
variable {α : Type u} {β : Type v} (A : NeighborhoodSystem α) (B : NeighborhoodSystem β)
noncomputable def constFunMap : ApproximableMap B (funSpace A B) := curry (proj₀ B A)
noncomputable def evalBotMap : ApproximableMap (funSpace A B) B :=
  (evalMap A B).comp (paired (idMap (funSpace A B)) (constMap (funSpace A B) A.bot))
end FunSpace
variable {α : Type u} (D : NeighborhoodSystem α)
end Scott1980.Neighborhood


