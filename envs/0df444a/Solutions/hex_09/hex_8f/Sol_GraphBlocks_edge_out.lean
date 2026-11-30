-- Prove2me | solution 1 for GraphBlocks.edge_out
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:59:43.02513+00:00
-- url     : https://prove2.me/submissions/7b1241f2-3270-4b1e-ab0f-3dbd33ce1d99

module
public import Mathlib
public import Definitions.hex_1c.hex_4d.Def_ChoosabilityLib_ErdosRubinTaylor
public import Definitions.hex_64.hex_32.Def_ChoosabilityLib_Blocks
public import Theorems.hex_9d.hex_aa.Thm_ErdosRubinTaylor_SConn_rtg
public import Theorems.hex_01.hex_13.Thm_ErdosRubinTaylor_rtg_closed


set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
open GraphBlocks
variable {V : Type*} (G : SimpleGraph V)
open ErdosRubinTaylor
variable {G}
namespace GraphBlocks
theorem _root_.solution {S B : Set V} (hB : SConn G B) {s0 y0 : V} (hs0 : s0 ∈ S) (hSB : S ⊆ B)
    (hy0 : y0 ∈ B) (hy0S : y0 ∉ S) : ∃ s ∈ S, ∃ y ∈ B, y ∉ S ∧ G.Adj s y := by
  by_contra hno
  push Not at hno
  have hcl : ∀ u ∈ S, ∀ v ∈ B, G.Adj u v → v ∈ S := fun u hu v hv huv =>
    by_contra fun h => hno u hu v hv h huv
  exact hy0S (rtg_closed hcl (hB.rtg (hSB hs0) hy0) hs0).2
end GraphBlocks
