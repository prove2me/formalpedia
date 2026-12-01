-- Prove2me | solution 1 for ThreeFlow.Inst.forty_z
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:29:42.355386+00:00
-- url     : https://prove2.me/submissions/fefb1be6-f7e1-4ecc-b3b0-49f960da9d83

module
public import Definitions.hex_69.hex_a0.Def_ThreeFlowLib_ThreeFlowLift
public import Definitions.hex_7f.hex_ea.Def_ThreeFlowLib_ThreeFlowForty

set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
open ThreeFlow.Inst
variable {I : Inst V E} {u a1 b1 a2 b2 : V} {p1 q1 p2 q2 : E}
namespace ThreeFlow.Inst
theorem _root_.solution : (I.forty u p1 q1 b1 p2 q2 b2).z = I.z := rfl
end ThreeFlow.Inst
