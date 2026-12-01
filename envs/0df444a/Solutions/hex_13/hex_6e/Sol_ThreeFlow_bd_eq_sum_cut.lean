-- Prove2me | solution 1 for ThreeFlow.bd_eq_sum_cut
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:36:16.946459+00:00
-- url     : https://prove2.me/submissions/45f36488-a975-4cea-98a7-93c7204e11d7

module
public import Definitions.hex_f4.hex_ed.Def_ThreeFlowLib_ThreeFlowFlip
public import Definitions.hex_7c.hex_47.Def_ThreeFlowLib_ThreeFlowAbsorb
public import Theorems.hex_b5.hex_5d.Thm_ThreeFlow_Ends_symm
public import Theorems.hex_15.hex_ed.Thm_ThreeFlow_bd_eq_sum_kappa
public import Theorems.hex_01.hex_88.Thm_ThreeFlow_kappa_of_not_crosses
public import Theorems.hex_eb.hex_4e.Thm_ThreeFlow_mem_cut_iff_crosses


set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
namespace ThreeFlow
theorem _root_.solution (M : MG V E) (g : E → ZMod 3) (v : V) :
    M.bd g v = ∑ e ∈ M.cut {v}, kappa M g v e := by
  rw [bd_eq_sum_kappa M g v M.act subset_rfl]
  symm
  refine sum_subset (filter_subset _ _) fun e he hc => ?_
  exact kappa_of_not_crosses (fun h => hc (mem_cut_iff_crosses.mpr h)) g
end ThreeFlow
