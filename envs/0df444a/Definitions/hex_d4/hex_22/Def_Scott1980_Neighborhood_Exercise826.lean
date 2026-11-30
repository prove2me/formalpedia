-- Prove2me | Definitions.hex_d4.hex_22.Def_Scott1980_Neighborhood_Exercise826
-- name    : Scott1980_Neighborhood_Exercise826
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T22:45:31.65974+00:00
-- url     : https://prove2.me/theorems/d422d4ae-4b11-579c-ba04-4d814ef9b515
-- title:
--   Exercise826
-- statement:
--   Definitions and structural lemmas for Exercise826, from Lars Warren Ericson (catskillsresearch/scott1980; see pinned Apache-2.0 LICENSE, NOTICE, and formalization.yaml)'s pinned Scott 1981: Universality of the neighborhood system U (Theorem 8.8) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise826.lean

import Definitions.hex_df.hex_33.Def_Scott1980_Neighborhood_Proposition810b
import Theorems.hex_18.hex_f1.Thm_Domain_Recursive_REPred_comp
import Theorems.hex_32.hex_59.Thm_Domain_Recursive_RecDecidable_comp

set_option autoImplicit true
namespace Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
noncomputable def Uapply (u x : U.Element) : U.Element :=
  (evalMap U U).toElementMap (pair (jArrow.toElementMap u) x)
noncomputable def Ulam (f : ApproximableMap U U) : U.Element :=
  iArrow.toElementMap (toFilter f)
universe u
variable {α : Type u} {E : NeighborhoodSystem α}
def translateAbs (a b body : ApproximableMap E E) : ApproximableMap E E :=
  b.comp (body.comp a)
end Scott1980.Neighborhood


