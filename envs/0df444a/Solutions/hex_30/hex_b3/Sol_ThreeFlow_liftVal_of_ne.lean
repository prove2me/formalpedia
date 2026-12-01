-- Prove2me | solution 1 for ThreeFlow.liftVal_of_ne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:23:12.096843+00:00
-- url     : https://prove2.me/submissions/0502ebbc-9ca0-44d0-ae60-7d003637a442

module
public import Definitions.hex_a5.hex_5c.Def_ThreeFlowLib_ThreeFlowMove
public import Definitions.hex_69.hex_a0.Def_ThreeFlowLib_ThreeFlowLift

set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
variable {M : MG V E} {u a b : V} {p q : E}
namespace ThreeFlow
theorem _root_.solution {f' : E → ZMod 3} {e : E} (he : e ≠ q) : liftVal M u p q b f' e = f' e :=
  Function.update_of_ne he _ _
end ThreeFlow
