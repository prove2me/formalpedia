-- Prove2me | solution 2 for PaperI.Sanity.K3_card_edgeFinset
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:14:54.579999+00:00
-- url     : https://prove2.me/submissions/3d242f03-6bbc-4216-961c-aeddd06aa2cf

module
public import Mathlib
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
public import Definitions.hex_ba.hex_f5.Def_ErdosPaperI_SimpleGraphBridgeSanity
set_option autoImplicit true
@[expose] public section
public section
open PaperI PaperI.Sanity
open Finset
theorem solution : (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = 3 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
