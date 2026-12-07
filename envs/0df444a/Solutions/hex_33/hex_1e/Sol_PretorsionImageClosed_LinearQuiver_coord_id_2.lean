-- Prove2me | solution 2 for PretorsionImageClosed.LinearQuiver.coord_id
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:16:30.144757+00:00
-- url     : https://prove2.me/submissions/28eb5cd9-2515-4e3c-a6fd-51e7bf8c9822

module
public import Definitions.hex_2b.hex_9e.Def_PretorsionImageClosed_LinearQuiver_Decomposition
public import Definitions.hex_86.hex_ac.Def_PretorsionImageClosed_LinearQuiver_Indecomposables
set_option autoImplicit true
@[expose] public section
public section
set_option autoImplicit false
noncomputable section
open PretorsionImageClosed
open CategoryTheory Limits
open PretorsionImageClosed.LinearQuiver
universe u
variable {k : Type u} [Field k] {n : ℕ}
theorem solution (a d i : Fin n) : coord (𝟙 (interval k a d)) i = if a ≤ i ∧ i ≤ d then 1 else 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
