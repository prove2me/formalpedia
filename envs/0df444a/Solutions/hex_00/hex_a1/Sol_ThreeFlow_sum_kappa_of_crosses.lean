-- Prove2me | solution 1 for ThreeFlow.sum_kappa_of_crosses
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:08:23.457398+00:00
-- url     : https://prove2.me/submissions/f4a9f3e6-f476-4495-9880-7f232eb771f9

module
public import Definitions.hex_5d.hex_70.Def_ThreeFlowLib_ThreeFlowCut
public import Definitions.hex_f9.hex_c9.Def_ThreeFlowLib_ThreeFlowDelete
public import Theorems.hex_d0.hex_5d.Thm_ThreeFlow_sum_kappa

set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
namespace ThreeFlow
theorem _root_.solution {M : MG V E} {A : Finset V} {e : E} (h : Crosses M A e)
    (g : E → ZMod 3) : ∑ v ∈ A, kappa M g v e = g e ∨ ∑ v ∈ A, kappa M g v e = -g e := by
  rw [sum_kappa]
  obtain ⟨ha, h⟩ := h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [ha, h1, h2]
end ThreeFlow
