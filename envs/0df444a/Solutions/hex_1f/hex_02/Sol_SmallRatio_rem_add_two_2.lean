-- Prove2me | solution 2 for SmallRatio.rem_add_two
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:29:56.537148+00:00
-- url     : https://prove2.me/submissions/114f09fa-ea2a-471d-972b-1ad4cfa40551

module
public import Definitions.hex_7b.hex_65.Def_SmallRatio_Defs
public import Definitions.hex_ce.hex_e4.Def_SmallRatio_Euclid
set_option autoImplicit true
@[expose] public section
public section
open SmallRatio
open Finset
variable {k h : ℕ}
theorem solution (j : ℕ) : rem k h (j + 2) = rem k h j % rem k h (j + 1) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
