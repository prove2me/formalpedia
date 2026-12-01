-- Prove2me | solution 1 for ThreeFlow.Inst.flip_d
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:37:48.990592+00:00
-- url     : https://prove2.me/submissions/6095ef18-0972-426d-9d57-f7700aceb788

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
namespace ThreeFlow.Inst
theorem _root_.solution (e : E) (A : Finset V) : (I.flip e).d A = I.d A := rfl
end ThreeFlow.Inst
