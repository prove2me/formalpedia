-- Prove2me | Definitions.hex_43.hex_28.Def_Scott1980_Neighborhood_Exercise411
-- name    : Scott1980_Neighborhood_Exercise411
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T09:11:43.53759+00:00
-- url     : https://prove2.me/theorems/432830e7-575c-57ee-9f9e-8e15c1f14ef7
-- title:
--   Exercise411
-- statement:
--   Definitions and structural lemmas for Exercise411, from Lars Warren Ericson (catskillsresearch/scott1980; see pinned Apache-2.0 LICENSE, NOTICE, and formalization.yaml)'s pinned Scott 1981: Universality of the neighborhood system U (Theorem 8.8) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise411.lean

import Definitions.hex_23.hex_e1.Def_Scott1980_Neighborhood_Exercise407
import Definitions.hex_a6.hex_d2.Def_Scott1980_Neighborhood_Exercise410
import Theorems.hex_18.hex_d4.Thm_Scott1980_Neighborhood_Isomorphic_trans

set_option autoImplicit true
namespace Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α}
namespace ApproximableMap
def inclMap (a : V.Element) : ApproximableMap (relSystem a) V where
  rel X Y := a.mem X ∧ V.mem Y ∧ X ⊆ Y
  rel_dom := fun h => h.1
  rel_cod := fun h => h.2.1
  master_rel := ⟨a.master_mem, V.master_mem, subset_rfl⟩
  inter_right := by
    rintro X Y Y' ⟨haX, hVY, hXY⟩ ⟨_, hVY', hXY'⟩
    exact ⟨haX, V.inter_mem hVY hVY' (a.sub haX) (Set.subset_inter hXY hXY'),
      Set.subset_inter hXY hXY'⟩
  mono := by
    rintro X X' Y Y' ⟨_, _, hXY⟩ hX'X hYY' haX' hVY'
    exact ⟨haX', hVY', (hX'X.trans hXY).trans hYY'⟩
end ApproximableMap
open ApproximableMap
universe u
end Scott1980.Neighborhood


