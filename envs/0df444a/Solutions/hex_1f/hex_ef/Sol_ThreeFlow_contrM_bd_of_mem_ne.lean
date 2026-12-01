-- Prove2me | solution 1 for ThreeFlow.contrM_bd_of_mem_ne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:12:45.727307+00:00
-- url     : https://prove2.me/submissions/2cf443e3-7208-4d76-83ba-9c8695b7178d

module
public import Definitions.hex_f9.hex_c9.Def_ThreeFlowLib_ThreeFlowDelete
public import Definitions.hex_92.hex_e2.Def_ThreeFlowLib_ThreeFlowContract

set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
variable (M : MG V E) {A : Finset V} {a : V}
namespace ThreeFlow
theorem _root_.solution (g : E → ZMod 3) {v : V} (hv : v ∈ A) (hva : v ≠ a) :
    (contrM M A a).bd g v = 0 := by
  simp only [MG.bd, contrM]
  refine sum_eq_zero fun e _ => ?_
  have h1 : (if M.tgt e ∈ A then a else M.tgt e) ≠ v := by
    split_ifs with h
    · exact fun h' => hva h'.symm
    · exact fun h' => h (h' ▸ hv)
  have h2 : (if M.src e ∈ A then a else M.src e) ≠ v := by
    split_ifs with h
    · exact fun h' => hva h'.symm
    · exact fun h' => h (h' ▸ hv)
  simp [h1, h2]
end ThreeFlow
