-- Prove2me | solution 1 for P2M_Scott1980_Neighborhood_embedFst_comp_proj__le_5fdec661e22c
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:05:09.999+00:00
-- url     : https://prove2.me/submissions/872106f7-d082-427a-ba03-0194842f6b2e

import Definitions.hex_db.hex_fe.Def_Scott1980_Neighborhood_Exercise817
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_6f.hex_07.Def_Scott1980_Neighborhood_Exercise820
import Theorems.hex_18.hex_f1.Thm_Domain_Recursive_REPred_comp
import Theorems.hex_32.hex_59.Thm_Domain_Recursive_RecDecidable_comp
import Theorems.hex_b1.hex_31.Thm_Scott1980_Neighborhood_ApproximableMap_toElementMap_comp
import Theorems.hex_bf.hex_32.Thm_Scott1980_Neighborhood_ApproximableMap_toElementMap_idMap
import Theorems.hex_40.hex_3d.Thm_Scott1980_Neighborhood_Isomorphic_prod
import Theorems.hex_4d.hex_08.Thm_Scott1980_Neighborhood_pair_le_pair_iff
import Theorems.hex_0c.hex_0b.Thm_Scott1980_Neighborhood_toElementMap_paired
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.toElementMap_idMap



set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
universe u v
variable {α : Type u} {β : Type v} (A : NeighborhoodSystem α) (B : NeighborhoodSystem β)
namespace Scott1980.Neighborhood
theorem _root_.solution : (embedFst A B).comp (proj₀ A B) ≤ idMap (prod A B) := by
  rw [le_iff_toElementMap_le]
  intro z
  rw [← pair_fst_snd z]
  set x := z.fst; set y := z.snd
  rw [toElementMap_comp, toElementMap_idMap, toElementMap_proj₀, fst_pair, embedFst,
    toElementMap_paired, toElementMap_idMap, toElementMap_constMap]
  exact pair_le_pair_iff.mpr ⟨le_refl x, B.bot_le y⟩
end Scott1980.Neighborhood
