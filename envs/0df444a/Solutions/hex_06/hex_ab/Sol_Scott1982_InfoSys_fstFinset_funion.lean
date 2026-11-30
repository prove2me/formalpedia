-- Prove2me | solution 1 for Scott1982.InfoSys.fstFinset_funion
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:09:58.582261+00:00
-- url     : https://prove2.me/submissions/20032eb3-7bb0-4cb1-a057-fce5da655a68

import Definitions.hex_b9.hex_d4.Def_Scott1982_Constructive
import Definitions.hex_c7.hex_b6.Def_Scott1982_Proposition23
import Definitions.hex_dc.hex_ac.Def_Scott1982_Product
import Theorems.hex_70.hex_2d.Thm_Scott1982_Constructive_mem_funion
attribute [local simp] Scott1982.Constructive.mem_funion



set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable (A : InfoSys α) (B : InfoSys β)
namespace Scott1982.InfoSys
theorem _root_.solution (u v : Finset (ProdToken A B)) :
    fstFinset A B (u ∪' v) = fstFinset A B u ∪' fstFinset A B v := by
  ext x
  constructor
  · intro hx
    rcases (mem_fstFinset A B).1 hx with ⟨p, hp, hbot, hx'⟩
    rcases mem_funion.mp hp with hp | hp
    · exact mem_funion.mpr (Or.inl ((mem_fstFinset A B).2 ⟨p, hp, hbot, hx'⟩))
    · exact mem_funion.mpr (Or.inr ((mem_fstFinset A B).2 ⟨p, hp, hbot, hx'⟩))
  · intro hx
    rcases mem_funion.mp hx with hx | hx
    · rcases (mem_fstFinset A B).1 hx with ⟨p, hp, hbot, hx'⟩
      exact (mem_fstFinset A B).2 ⟨p, mem_funion.mpr (Or.inl hp), hbot, hx'⟩
    · rcases (mem_fstFinset A B).1 hx with ⟨p, hp, hbot, hx'⟩
      exact (mem_fstFinset A B).2 ⟨p, mem_funion.mpr (Or.inr hp), hbot, hx'⟩
end Scott1982.InfoSys
