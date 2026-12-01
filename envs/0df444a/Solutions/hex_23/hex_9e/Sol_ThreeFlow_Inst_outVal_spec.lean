-- Prove2me | solution 1 for ThreeFlow.Inst.outVal_spec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:34:24.370422+00:00
-- url     : https://prove2.me/submissions/ced394c4-38ba-48d2-b8a3-aa5350b31359

module
public import Definitions.hex_7f.hex_ea.Def_ThreeFlowLib_ThreeFlowForty
public import Definitions.hex_f4.hex_ed.Def_ThreeFlowLib_ThreeFlowFlip
public import Theorems.hex_b7.hex_c9.Thm_ThreeFlow_Ends_kappa_one
public import Theorems.hex_8f.hex_de.Thm_ThreeFlow_Ends_kappa_one_sq
public import Theorems.hex_1f.hex_b4.Thm_ThreeFlow_Ends_kappa_swap
public import Theorems.hex_b5.hex_5d.Thm_ThreeFlow_Ends_symm
public import Theorems.hex_ca.hex_78.Thm_ThreeFlow_kappa_eq_mul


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
theorem _root_.solution {M : MG V E} {q : E} {x v : V} (h : Ends M q x v) (hxv : x ≠ v) :
    outVal M x q ≠ 0 ∧ kappa M (fun _ => outVal M x q) x q = -1 ∧
      kappa M (fun _ => outVal M x q) v q = 1 := by
  have hsq := h.kappa_one_sq hxv
  have hx : kappa M (fun _ => outVal M x q) x q = -1 := by
    rw [kappa_eq_mul, outVal]
    linear_combination -hsq
  refine ⟨?_, hx, ?_⟩
  · unfold outVal
    rcases h.kappa_one hxv with h' | h' <;> rw [h'] <;> decide
  · rw [h.symm.kappa_swap (Ne.symm hxv), hx, neg_neg]
end ThreeFlow.Inst
