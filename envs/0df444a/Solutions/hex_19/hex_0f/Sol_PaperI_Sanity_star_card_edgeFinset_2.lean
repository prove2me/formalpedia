-- Prove2me | solution 2 for PaperI.Sanity.star_card_edgeFinset
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:14:21.989978+00:00
-- url     : https://prove2.me/submissions/465d66f1-829c-4fb7-9482-a7c5a4c8d7c6

module
public import Mathlib
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
public import Definitions.hex_ba.hex_f5.Def_ErdosPaperI_SimpleGraphBridgeSanity
set_option autoImplicit true
@[expose] public section
public section
open PaperI PaperI.Sanity
open Finset
theorem solution : star.edgeFinset.card = 3 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
