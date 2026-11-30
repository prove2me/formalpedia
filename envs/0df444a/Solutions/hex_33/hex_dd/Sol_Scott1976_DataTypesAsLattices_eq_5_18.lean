-- Prove2me | solution 1 for Scott1976.DataTypesAsLattices.eq_5_18
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T04:01:41.426271+00:00
-- url     : https://prove2.me/submissions/203585dd-195b-4222-b16c-529b47b6054b

import Mathlib.Algebra.Ring.Parity
import Definitions.hex_c1.hex_c3.Def_Scott1976_DataTypesAsLattices_Retracts
import Definitions.hex_a3.hex_89.Def_Scott1976_DataTypesAsLattices_Closures
import Theorems.hex_ad.hex_78.Thm_Scott1976_DataTypesAsLattices_Icomb_app
import Theorems.hex_1e.hex_0c.Thm_Scott1976_DataTypesAsLattices_funOf_monotone_left
import Theorems.hex_fd.hex_4d.Thm_Scott1976_DataTypesAsLattices_mem_botElem
import Theorems.hex_a8.hex_30.Thm_Scott1976_DataTypesAsLattices_mem_e
import Theorems.hex_6d.hex_63.Thm_Scott1976_DataTypesAsLattices_mem_ofNat
import Theorems.hex_4b.hex_8d.Thm_Scott1976_DataTypesAsLattices_mem_topElem
import Theorems.hex_ed.hex_8e.Thm_Scott1976_DataTypesAsLattices_retract_app
attribute [local simp] Scott1976.DataTypesAsLattices.mem_botElem
attribute [local simp] Scott1976.DataTypesAsLattices.mem_e
attribute [local simp] Scott1976.DataTypesAsLattices.mem_ofNat
attribute [local simp] Scott1976.DataTypesAsLattices.mem_topElem



set_option autoImplicit true
open Scott1976 Scott1976.DataTypesAsLattices
namespace Scott1976.DataTypesAsLattices
theorem _root_.solution {a : Pomega} (ha : IsClosure a) (x : Pomega) :
    Vapply a x ⊆ funOf a x := by
  intro k hk
  have hx : x ⊆ funOf a x := by
    have := funOf_monotone_left ha.1 x
    rwa [Icomb_app] at this
  have haa : funOf a (funOf a x) ⊆ funOf a x := by
    simp [retract_app ha.2]
  exact hk (funOf a x) ⟨hx, haa⟩
end Scott1976.DataTypesAsLattices
