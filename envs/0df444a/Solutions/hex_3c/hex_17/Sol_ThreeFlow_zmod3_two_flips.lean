-- Prove2me | solution 1 for ThreeFlow.zmod3_two_flips
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:13:43.973157+00:00
-- url     : https://prove2.me/submissions/4a479f3e-661e-4699-b0b4-844f55e617f1

module
public import Definitions.hex_92.hex_e2.Def_ThreeFlowLib_ThreeFlowContract
public import Definitions.hex_41.hex_1e.Def_ThreeFlowLib_ThreeFlowSplit

set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
namespace ThreeFlow
theorem _root_.solution (s1 s2 t : ZMod 3) (h1 : s1 = 1 ∨ s1 = -1) (h2 : s2 = 1 ∨ s2 = -1) :
    ∃ x1 x2 : ZMod 3, (x1 = 1 ∨ x1 = -1) ∧ (x2 = 1 ∨ x2 = -1) ∧
      s1 * (x1 - 1) + s2 * (x2 - 1) = t := by
  revert s1 s2 t
  decide
end ThreeFlow
