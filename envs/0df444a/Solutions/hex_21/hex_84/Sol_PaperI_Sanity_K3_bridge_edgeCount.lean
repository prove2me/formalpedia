-- Prove2me | solution 1 for PaperI.Sanity.K3_bridge_edgeCount
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:09:26.975167+00:00
-- url     : https://prove2.me/submissions/2f552b17-4315-4685-9058-500549579e0e

module
public import Mathlib
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
public import Definitions.hex_ba.hex_f5.Def_ErdosPaperI_SimpleGraphBridgeSanity
public import Theorems.hex_e0.hex_86.Thm_PaperI_Sanity_K3_hcl
public import Theorems.hex_54.hex_24.Thm_PaperI_Sanity_K3_hind
public import Theorems.hex_e7.hex_a1.Thm_PaperI_Split_edgeCount_eq
public import Theorems.hex_0d.hex_6b.Thm_PaperI_Split_ofEquiv_edgeCount_eq


set_option autoImplicit true
@[expose] public section
public section
open PaperI PaperI.Sanity
open Finset
namespace PaperI.Sanity
theorem _root_.solution :
    (Split.ofEquiv (⊤ : SimpleGraph (Fin 3)) eK3).edgeCount =
      (⊤ : SimpleGraph (Fin 3)).edgeFinset.card :=
  Split.ofEquiv.edgeCount_eq K3_hcl K3_hind
end PaperI.Sanity
