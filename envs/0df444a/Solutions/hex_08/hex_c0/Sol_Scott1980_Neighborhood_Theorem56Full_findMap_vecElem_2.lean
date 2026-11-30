-- Prove2me | solution 2 for Scott1980.Neighborhood.Theorem56Full.findMap_vecElem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:07:28.996207+00:00
-- url     : https://prove2.me/submissions/ce0379d4-1dc0-4b6b-b14a-109207721020

import Definitions.hex_f0.hex_1a.Def_Scott1980_Neighborhood_Example43
import Definitions.hex_be.hex_2e.Def_Scott1980_Neighborhood_Exercise326
import Definitions.hex_c6.hex_18.Def_Scott1980_Neighborhood_Exercise511
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Mathlib.Computability.PartrecBasis
import Definitions.hex_e0.hex_db.Def_Scott1980_Neighborhood_Theorem56Full
import Theorems.hex_cd.hex_69.Thm_Scott1980_Neighborhood_Theorem56Full_push_natElem_vecElem
import Theorems.hex_b1.hex_31.Thm_Scott1980_Neighborhood_ApproximableMap_toElementMap_comp
import Theorems.hex_bf.hex_32.Thm_Scott1980_Neighborhood_ApproximableMap_toElementMap_idMap
import Theorems.hex_b8.hex_2d.Thm_Scott1980_Neighborhood_Example43_predMap_bot
import Theorems.hex_cf.hex_38.Thm_Scott1980_Neighborhood_Example43_predMap_natElem_succ
import Theorems.hex_98.hex_0a.Thm_Scott1980_Neighborhood_Example43_predMap_natElem_zero
import Theorems.hex_ca.hex_85.Thm_Scott1980_Neighborhood_Example43_succMap_bot
import Theorems.hex_0e.hex_7e.Thm_Scott1980_Neighborhood_Example43_succMap_natElem
import Theorems.hex_ec.hex_79.Thm_Scott1980_Neighborhood_Example43_zeroMap_bot
import Theorems.hex_60.hex_4b.Thm_Scott1980_Neighborhood_Example43_zeroMap_natElem_succ
import Theorems.hex_9c.hex_6c.Thm_Scott1980_Neighborhood_Example43_zeroMap_natElem_zero
import Theorems.hex_0c.hex_0b.Thm_Scott1980_Neighborhood_toElementMap_paired
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.toElementMap_idMap



set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Theorem56Full
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap
open Scott1980.Neighborhood.Example43 (N natElem zeroElt succMap predMap zeroMap
  succMap_natElem succMap_bot predMap_natElem_succ predMap_natElem_zero predMap_bot
  zeroMap_natElem_zero zeroMap_natElem_succ zeroMap_bot constLiftN)
open Scott1980.Neighborhood.Exercise326 (cond)
open Scott1980.Neighborhood.Exercise511 (head tail push)
variable (φf : ApproximableMap 𝒩 N)
namespace Scott1980.Neighborhood.Theorem56Full
theorem _root_.solution {n : ℕ} (v : List.Vector ℕ n) :
    (findMap φf).toElementMap (vecElem v) = (searchMap φf).toElementMap (vecElem (0 ::ᵥ v)) := by
  rw [findMap, toElementMap_comp, toElementMap_comp, toElementMap_paired, toElementMap_constMap,
    toElementMap_idMap, push_natElem_vecElem]
end Scott1980.Neighborhood.Theorem56Full
