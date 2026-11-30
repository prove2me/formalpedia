-- Prove2me | solution 1 for Scott1980.Neighborhood.ApproximableMap.fixElement_eq_supChain
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T15:55:22.712129+00:00
-- url     : https://prove2.me/submissions/0a2ae603-194a-4a0f-b905-2fba12973f01

import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_32.hex_0a.Def_Scott1980_Neighborhood_Exercise408
import Theorems.hex_08.hex_28.Thm_Scott1980_Neighborhood_ApproximableMap_mem_supChain
import Theorems.hex_bb.hex_97.Thm_Scott1980_Neighborhood_ApproximableMap_ext
import Theorems.hex_fe.hex_9c.Thm_Scott1980_Neighborhood_ApproximableMap_mem_fixElement
attribute [local simp] Scott1980.Neighborhood.ApproximableMap.mem_fixElement



set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α}
open Scott1980.Neighborhood.ApproximableMap
namespace Scott1980.Neighborhood.ApproximableMap
theorem _root_.solution (f : ApproximableMap V V) :
    f.fixElement = supChain f.iterElem (iterElem_monotone f) := by
  apply Element.ext
  intro X
  rw [mem_supChain, mem_fixElement]
  constructor
  · rintro ⟨n, hn⟩; exact ⟨n, (mem_iterElem f n).mpr hn⟩
  · rintro ⟨n, hn⟩; exact ⟨n, (mem_iterElem f n).mp hn⟩
end Scott1980.Neighborhood.ApproximableMap
