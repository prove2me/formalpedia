-- Prove2me | solution 1 for GraphBlocks.sconn_singleton
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:31:18.279131+00:00
-- url     : https://prove2.me/submissions/ca39e9e6-3e70-49d9-8e5a-7df360bdc585

module
public import Mathlib
public import Definitions.hex_1c.hex_4d.Def_ChoosabilityLib_ErdosRubinTaylor
public import Definitions.hex_64.hex_32.Def_ChoosabilityLib_Blocks
public import Theorems.hex_0a.hex_e9.Thm_ErdosRubinTaylor_sconn_of_hub


set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
open GraphBlocks
variable {V : Type*} (G : SimpleGraph V)
open ErdosRubinTaylor
variable {G}
namespace GraphBlocks
theorem _root_.solution (a : V) : SConn G {a} :=
  sconn_of_hub rfl fun v hv => by rw [Set.mem_singleton_iff.1 hv]
end GraphBlocks
