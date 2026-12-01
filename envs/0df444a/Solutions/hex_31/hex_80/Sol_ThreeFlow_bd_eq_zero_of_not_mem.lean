-- Prove2me | solution 1 for ThreeFlow.bd_eq_zero_of_not_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:08:26.772653+00:00
-- url     : https://prove2.me/submissions/de9a865b-0e8d-461b-9986-545f8db4849b

module
public import Definitions.hex_5d.hex_70.Def_ThreeFlowLib_ThreeFlowCut
public import Definitions.hex_f9.hex_c9.Def_ThreeFlowLib_ThreeFlowDelete

set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
namespace ThreeFlow
theorem _root_.solution {M : MG V E} {S : Finset V}
    (hS : ∀ e ∈ M.act, M.src e ∈ S ∧ M.tgt e ∈ S) (g : E → ZMod 3) {v : V} (hv : v ∉ S) :
    M.bd g v = 0 := by
  refine sum_eq_zero fun e he => ?_
  have h1 : M.tgt e ≠ v := fun h => hv (h ▸ (hS e he).2)
  have h2 : M.src e ≠ v := fun h => hv (h ▸ (hS e he).1)
  simp [h1, h2]
end ThreeFlow
