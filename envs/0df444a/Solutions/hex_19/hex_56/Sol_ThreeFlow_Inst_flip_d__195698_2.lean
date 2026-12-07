-- Prove2me | solution 2 for ThreeFlow.Inst.flip_d
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:05:19.241031+00:00
-- url     : https://prove2.me/submissions/28426a6a-daaa-4d79-a8ea-0fbd437b7c39

module
public import Definitions.hex_7f.hex_ea.Def_ThreeFlowLib_ThreeFlowForty
public import Definitions.hex_f4.hex_ed.Def_ThreeFlowLib_ThreeFlowFlip
set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
open ThreeFlow.Inst
variable {I : Inst V E}
theorem solution (e : E) (A : Finset V) : (I.flip e).d A = I.d A := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
