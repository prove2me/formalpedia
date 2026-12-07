-- Prove2me | solution 2 for PaperI.Sanity.K3_bridge_n
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:34:34.144106+00:00
-- url     : https://prove2.me/submissions/c4807160-36ce-47cb-81a0-808646a3e93d

module
public import Mathlib
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
public import Definitions.hex_ba.hex_f5.Def_ErdosPaperI_SimpleGraphBridgeSanity
set_option autoImplicit true
@[expose] public section
public section
open PaperI PaperI.Sanity
open Finset
theorem solution : (Split.ofEquiv (⊤ : SimpleGraph (Fin 3)) eK3).n = Fintype.card (Fin 3) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
