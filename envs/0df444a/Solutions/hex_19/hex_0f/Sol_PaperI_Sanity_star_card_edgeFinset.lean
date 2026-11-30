-- Prove2me | solution 1 for PaperI.Sanity.star_card_edgeFinset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:10:08.64336+00:00
-- url     : https://prove2.me/submissions/39a32efd-21d2-46e6-b5aa-b123dbc0f0ec

module
public import Mathlib
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
public import Definitions.hex_ba.hex_f5.Def_ErdosPaperI_SimpleGraphBridgeSanity

set_option autoImplicit true
@[expose] public section
public section
open PaperI PaperI.Sanity
open Finset
namespace PaperI.Sanity
theorem _root_.solution : star.edgeFinset.card = 3 := by decide
end PaperI.Sanity
