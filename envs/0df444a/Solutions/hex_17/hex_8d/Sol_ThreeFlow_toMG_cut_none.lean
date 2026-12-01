-- Prove2me | solution 1 for ThreeFlow.toMG_cut_none
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:00:07.205433+00:00
-- url     : https://prove2.me/submissions/6b65342a-e0a4-4af6-8ef4-e3824adea8d0

module
public import Definitions.hex_a1.hex_45.Def_ThreeFlowLib_ThreeFlowDefs
public import Definitions.hex_37.hex_43.Def_ThreeFlowLib_SixFlowTutte
public import Definitions.hex_5b.hex_3b.Def_ThreeFlowLib_ThreeFlowBridge
public import Theorems.hex_fb.hex_83.Thm_SixFlow_MG_mem_cut


set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
omit [DecidableEq V]
namespace ThreeFlow
theorem _root_.solution : (toMG G).cut {none} = ∅ := by
  ext d
  simp [MG.mem_cut, toMG]
end ThreeFlow
