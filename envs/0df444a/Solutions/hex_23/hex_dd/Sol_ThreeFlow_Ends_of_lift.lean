-- Prove2me | solution 1 for ThreeFlow.Ends.of_lift
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:29:44.731829+00:00
-- url     : https://prove2.me/submissions/bfdc6dd5-660a-42cf-bc92-de8fc0bc26c2

module
public import Definitions.hex_69.hex_a0.Def_ThreeFlowLib_ThreeFlowLift
public import Definitions.hex_7f.hex_ea.Def_ThreeFlowLib_ThreeFlowForty
public import Theorems.hex_70.hex_38.Thm_ThreeFlow_Inst_contrRoot_z
public import Theorems.hex_cb.hex_a4.Thm_ThreeFlow_Inst_contrW_z
attribute [local simp] ThreeFlow.Inst.contrRoot_z
attribute [local simp] ThreeFlow.Inst.contrW_z



set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
variable {M : MG V E} {u a b x y : V} {p q e : E}
namespace ThreeFlow
namespace Ends
theorem _root_.solution (h : Ends (liftPair M u p q b) e x y) (hp : e ≠ p) : Ends M e x y := by
  refine ⟨mem_of_mem_erase h.1, ?_⟩
  have := h.2
  simp only [liftPair, Function.update_of_ne hp] at this
  exact this
end Ends
end ThreeFlow
