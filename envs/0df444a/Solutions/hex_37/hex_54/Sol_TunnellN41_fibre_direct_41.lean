-- Prove2me | solution 1 for TunnellN41.fibre_direct_41
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:48:18.790472+00:00
-- url     : https://prove2.me/submissions/d0229629-5a46-47b6-9d4a-05f3812da4a7

import Definitions.hex_67.hex_36.Def_TunnellMap_N41TotalMap
import Definitions.hex_9e.hex_03.Def_Palomar_EntryB_Solution
import Theorems.hex_7d.hex_26.Thm_TunnellN41_tunnellMap41_apply
import Theorems.hex_5f.hex_09.Thm_TunnellMap_Examples41_tunnellMapTotal41_fibre_direct


set_option autoImplicit true
open TunnellN41
open TunnellMap TunnellMap.Examples41
namespace TunnellN41
theorem _root_.solution (p : BRep 41) :
    tunnellMap41 p = targetDirect ↔
      p = sourceDirectEven ∨ p = sourceDirectOdd := by
  rw [tunnellMap41_apply, Equiv.symm_apply_eq]
  rw [show aEquiv 41 targetDirect = TunnellMap.Examples41.targetDirect41 from rfl]
  rw [TunnellMap.Examples41.tunnellMapTotal41_fibre_direct (bEquiv 41 p)]
  constructor
  · rintro (h | h)
    · exact Or.inl ((bEquiv 41).injective h)
    · exact Or.inr ((bEquiv 41).injective h)
  · rintro (h | h)
    · exact Or.inl (by rw [h]; rfl)
    · exact Or.inr (by rw [h]; rfl)
end TunnellN41
