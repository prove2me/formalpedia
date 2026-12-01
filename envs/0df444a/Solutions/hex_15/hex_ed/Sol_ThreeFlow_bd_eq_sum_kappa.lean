-- Prove2me | solution 1 for ThreeFlow.bd_eq_sum_kappa
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:03:24.088995+00:00
-- url     : https://prove2.me/submissions/9f8eabc3-b813-4944-b2c5-8886d4f76e09

module
public import Definitions.hex_cb.hex_e2.Def_ThreeFlowLib_ThreeFlowInst
public import Definitions.hex_5d.hex_70.Def_ThreeFlowLib_ThreeFlowCut

set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
namespace ThreeFlow
theorem _root_.solution (M : MG V E) (g : E → ZMod 3) (v : V) (T : Finset E) (hT : M.act ⊆ T) :
    M.bd g v = ∑ e ∈ T, kappa M g v e := by
  rw [MG.bd, ← sum_subset hT]
  · exact sum_congr rfl fun e he => by simp [kappa, he]
  · intro e _ he
    simp [kappa, he]
end ThreeFlow
