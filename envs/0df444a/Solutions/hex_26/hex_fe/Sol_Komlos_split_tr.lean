-- Prove2me | solution 1 for Komlos.split_tr
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:03:22.834435+00:00
-- url     : https://prove2.me/submissions/ae296a62-a3db-437b-a46d-9d75550abbc8

module
public import Definitions.hex_36.hex_f2.Def_Komlos_ShiftDistance
public import Definitions.hex_e4.hex_f5.Def_Komlos_Split

set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finsupp Finset
variable {E : Type*}
variable [AddCommGroup E] [Module ℝ E]
omit [Module ℝ E]
namespace Komlos
theorem _root_.solution (v u : E) (P : E →₀ ℝ) : split v (tr u P) = tr ((u, 0) : E × ℝ) (split v P) := by
  ext ⟨x, b⟩
  rw [tr_apply, Prod.mk_sub_mk, sub_zero]
  rcases eq_or_ne b 0 with rfl | h0
  · rw [split_apply_zero, split_apply_zero, tr_apply, tr_apply, sub_add_eq_add_sub x u v,
      sub_right_comm x u v]
  rcases eq_or_ne b 1 with rfl | h1
  · rw [split_apply_one, split_apply_one, tr_apply, tr_apply, sub_add_eq_add_sub x u v,
      sub_right_comm x u v]
  · rw [split_apply_of_ne _ _ h0 h1, split_apply_of_ne _ _ h0 h1]
end Komlos
