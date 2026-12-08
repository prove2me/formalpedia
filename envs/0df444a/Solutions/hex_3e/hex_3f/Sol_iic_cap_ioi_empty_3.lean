-- Prove2me | solution 3 for iic_cap_ioi_empty
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:44:46.245002+00:00
-- url     : https://prove2.me/submissions/430e72d1-6361-45fa-8658-619e7e4455b5

import Mathlib
import Definitions.hex_fc.hex_ea.Def_OneMfld_ClassifyInterval
set_option autoImplicit true
open Function
open Set
theorem solution (y : Real) : (Iic y ∩ Ioi y) = ∅ := by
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
  | (try unfold Iic; try unfold Ioi; first | rfl | simp_all | ring | omega | grind | aesop)
