-- Prove2me | solution 3 for SmallRatio.rem_add_two
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:21:55.525372+00:00
-- url     : https://prove2.me/submissions/9b91f3d7-e894-47cf-a12b-60ace0bc25fd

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold rem; first | rfl | omega | ring | norm_num | simp_all | grind)
