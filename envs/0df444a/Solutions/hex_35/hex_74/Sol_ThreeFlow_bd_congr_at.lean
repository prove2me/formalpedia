-- Prove2me | solution 1 for ThreeFlow.bd_congr_at
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:08:24.826316+00:00
-- url     : https://prove2.me/submissions/c0bb85de-4c01-4bd5-98c0-d4f9e6cb0a37

module
public import Definitions.hex_5d.hex_70.Def_ThreeFlowLib_ThreeFlowCut
public import Definitions.hex_f9.hex_c9.Def_ThreeFlowLib_ThreeFlowDelete
public import Theorems.hex_fb.hex_83.Thm_SixFlow_MG_mem_cut


set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
namespace ThreeFlow
theorem _root_.solution (M : MG V E) {f g : E → ZMod 3} {v : V}
    (h : ∀ e ∈ M.cut {v}, f e = g e) : M.bd f v = M.bd g v := by
  refine sum_congr rfl fun e he => ?_
  by_cases hc : e ∈ M.cut {v}
  · rw [h e hc]
  · rw [MG.mem_cut] at hc
    simp only [mem_singleton] at hc
    by_cases h1 : M.tgt e = v <;> by_cases h2 : M.src e = v <;> simp_all
end ThreeFlow
