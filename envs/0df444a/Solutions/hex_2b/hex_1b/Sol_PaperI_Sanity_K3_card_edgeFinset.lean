-- Prove2me | solution 1 for PaperI.Sanity.K3_card_edgeFinset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:09:23.272431+00:00
-- url     : https://prove2.me/submissions/708c67ab-d675-4f79-a366-3269b0b66e74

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
theorem _root_.solution : (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = 3 := by decide
end PaperI.Sanity
