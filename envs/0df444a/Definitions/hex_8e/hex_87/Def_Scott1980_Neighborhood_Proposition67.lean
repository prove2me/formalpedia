-- Prove2me | Definitions.hex_8e.hex_87.Def_Scott1980_Neighborhood_Proposition67
-- name    : Scott1980_Neighborhood_Proposition67
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T06:00:44.076132+00:00
-- url     : https://prove2.me/theorems/8e879c6d-fc36-56cb-bb82-1f188f6698ed
-- title:
--   Proposition67
-- statement:
--   Definitions and structural lemmas for Proposition67, from Lars Warren Ericson (catskillsresearch/scott1980; see pinned Apache-2.0 LICENSE, NOTICE, and formalization.yaml)'s pinned Scott 1981: Universality of the neighborhood system U (Theorem 8.8) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition67.lean

import Definitions.hex_5c.hex_68.Def_Scott1980_Neighborhood_Definition63
import Theorems.hex_7c.hex_d8.Thm_Scott1980_Neighborhood_Isomorphic_symm

set_option autoImplicit true
namespace Scott1980.Neighborhood
universe u
variable {Obj : Type u} [Category Obj] {T : Endofunctor Obj}
abbrev tStr (A : TAlgebra T) : TAlgebra T where
  carrier := T.obj A.carrier
  str := T.map A.str
def strHom (A : TAlgebra T) : AlgHom (tStr A) A where
  hom := A.str
  comm := rfl
theorem str_comp_desc (A : TAlgebra T) (hA : IsInitial A) :
    A.str ⊚ (hA.desc (tStr A)).hom = Category.id A.carrier := by
  have h : (strHom A).comp (hA.desc (tStr A)) = AlgHom.id A := by
    rw [hA.uniq A ((strHom A).comp (hA.desc (tStr A))), hA.uniq A (AlgHom.id A)]
  exact congrArg AlgHom.hom h
def lambek (A : TAlgebra T) (hA : IsInitial A) : Iso (T.obj A.carrier) A.carrier where
  hom := A.str
  inv := (hA.desc (tStr A)).hom
  inv_hom_id := str_comp_desc A hA
  hom_inv_id :=
    calc (hA.desc (tStr A)).hom ⊚ A.str
        = (tStr A).str ⊚ T.map (hA.desc (tStr A)).hom := (hA.desc (tStr A)).comm
      _ = T.map A.str ⊚ T.map (hA.desc (tStr A)).hom := rfl
      _ = T.map (A.str ⊚ (hA.desc (tStr A)).hom) := (T.map_comp _ _).symm
      _ = T.map (Category.id A.carrier) := by rw [str_comp_desc A hA]
      _ = Category.id (T.obj A.carrier) := T.map_id _
end Scott1980.Neighborhood


