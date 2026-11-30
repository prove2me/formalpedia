-- Prove2me | solution 2 for Scott1980.Neighborhood.smashFadeInner_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:39:27.081899+00:00
-- url     : https://prove2.me/submissions/a69b90bc-90c4-412b-97d7-b12a64265ee4

import Definitions.hex_f1.hex_29.Def_Scott1980_Neighborhood_Example84
import Definitions.hex_3a.hex_02.Def_Scott1980_Neighborhood_Definition83
import Definitions.hex_76.hex_4f.Def_Scott1980_Neighborhood_Exercise510
import Definitions.hex_4a.hex_ac.Def_Scott1980_Neighborhood_Example84b
import Theorems.hex_b1.hex_31.Thm_Scott1980_Neighborhood_ApproximableMap_toElementMap_comp
import Theorems.hex_bf.hex_32.Thm_Scott1980_Neighborhood_ApproximableMap_toElementMap_idMap
import Theorems.hex_0c.hex_0b.Thm_Scott1980_Neighborhood_toElementMap_paired
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.toElementMap_idMap



set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap ApproximableMap₂
variable {α β : Type*} {D : NeighborhoodSystem α} {E : NeighborhoodSystem β}
namespace Scott1980.Neighborhood
theorem _root_.solution {z : (prod D E).Element} {Z : Set (α ⊕ β)} :
    (smashFadeInner.toElementMap z).mem Z ↔
      (prod D E).mem Z ∧ (Z = (prod D E).master ∨ (z.snd ≠ E.bot ∧ z.mem Z)) := by
  show (((fade (D := prod D E)).comp
    (paired ((check (D := E)).comp (proj₁ D E)) (idMap (prod D E)))).toElementMap z).mem Z ↔ _
  rw [toElementMap_comp, toElementMap_paired, toElementMap_comp, toElementMap_proj₁,
    toElementMap_idMap, mem_toElementMap_fade, check_toElementMap_mem_zero_iff]
end Scott1980.Neighborhood
