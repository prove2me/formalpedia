-- Prove2me | solution 3 for FixedNumerator.norm_lam3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:21:31.686179+00:00
-- url     : https://prove2.me/submissions/9bfde925-12f0-4b58-ab01-56f0f4b0aa1b

module
public import Definitions.hex_43.hex_cc.Def_FixedNumerator_Local
public import Definitions.hex_12.hex_28.Def_FixedNumerator_Split
set_option autoImplicit true
@[expose] public section
public section
open Complex Finset
open FixedNumerator
theorem solution : lam3.norm = 8 := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold lam3.norm; first | rfl | ring | abel | norm_num | simp_all | grind)
