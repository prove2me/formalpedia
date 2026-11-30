-- Prove2me | Definitions.hex_38.hex_aa.Def_Scott1980_Neighborhood_Definition68
-- name    : Scott1980_Neighborhood_Definition68
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T08:46:44.555765+00:00
-- url     : https://prove2.me/theorems/38aa72a5-968a-55e4-855b-55c837a4972d
-- title:
--   Definition68
-- statement:
--   Definitions and structural lemmas for Definition68, from Lars Warren Ericson (catskillsresearch/scott1980; see pinned Apache-2.0 LICENSE, NOTICE, and formalization.yaml)'s pinned Scott 1981: Universality of the neighborhood system U (Theorem 8.8) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition68.lean

import Definitions.hex_5c.hex_68.Def_Scott1980_Neighborhood_Definition63
import Definitions.hex_76.hex_4f.Def_Scott1980_Neighborhood_Exercise510
set_option autoImplicit true
namespace Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise510
universe u
def idEndofunctor (Obj : Type u) [Category Obj] : Endofunctor Obj where
  obj X := X
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl
def ContinuousOnMaps (T : Endofunctor DomainObj) : Prop :=
  ∀ D E : DomainObj,
    ∃ Φ : ApproximableMap (strictFun D.sys E.sys) (strictFun (T.obj D).sys (T.obj E).sys),
      ∀ f : StrictMap D.sys E.sys,
        (toStrictMap (Φ.toElementMap (toStrictFilter f))).1 = T.map (X := D) (Y := E) f.1
end Scott1980.Neighborhood


