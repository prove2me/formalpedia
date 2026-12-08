-- Prove2me | solution 3 for PretorsionImageClosed.LinearQuiver.coord_id
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:23:26.748599+00:00
-- url     : https://prove2.me/submissions/4bf2ea24-d40f-4308-8301-70d1ec97a136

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
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold coord; try unfold interval; first | rfl | simp_all | ring | omega | grind | aesop)
