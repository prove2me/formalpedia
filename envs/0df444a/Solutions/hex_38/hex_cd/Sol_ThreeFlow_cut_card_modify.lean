-- Prove2me | solution 1 for ThreeFlow.cut_card_modify
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:05:12.903204+00:00
-- url     : https://prove2.me/submissions/6e6cc99e-d814-4a11-b825-34df72e71b78

module
public import Definitions.hex_cb.hex_e2.Def_ThreeFlowLib_ThreeFlowInst
public import Definitions.hex_5d.hex_70.Def_ThreeFlowLib_ThreeFlowCut
public import Theorems.hex_b4.hex_ed.Thm_ThreeFlow_card_cut_eq_sdiff_add
public import Theorems.hex_12.hex_a3.Thm_ThreeFlow_cut_sdiff_eq_of_agreeOff

set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
namespace ThreeFlow
theorem _root_.solution {M M' : MG V E} {F : Finset E} (h : AgreeOff M M' F) (A : Finset V) :
    (M'.cut A).card + ∑ e ∈ F, chi M A e = (M.cut A).card + ∑ e ∈ F, chi M' A e := by
  rw [card_cut_eq_sdiff_add M A F, card_cut_eq_sdiff_add M' A F, cut_sdiff_eq_of_agreeOff h A]
  ring
end ThreeFlow
