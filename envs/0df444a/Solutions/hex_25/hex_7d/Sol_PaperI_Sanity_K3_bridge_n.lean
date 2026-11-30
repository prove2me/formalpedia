-- Prove2me | solution 1 for PaperI.Sanity.K3_bridge_n
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:09:30.694895+00:00
-- url     : https://prove2.me/submissions/a6f1e205-eaae-4422-942c-be6c32ab09a8

module
public import Mathlib
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
public import Definitions.hex_ba.hex_f5.Def_ErdosPaperI_SimpleGraphBridgeSanity
public import Theorems.hex_da.hex_f6.Thm_PaperI_Split_n_eq
public import Theorems.hex_87.hex_10.Thm_PaperI_Split_ofEquiv_n_eq


set_option autoImplicit true
@[expose] public section
public section
open PaperI PaperI.Sanity
open Finset
namespace PaperI.Sanity
theorem _root_.solution : (Split.ofEquiv (⊤ : SimpleGraph (Fin 3)) eK3).n = Fintype.card (Fin 3) :=
  Split.ofEquiv.n_eq
end PaperI.Sanity
