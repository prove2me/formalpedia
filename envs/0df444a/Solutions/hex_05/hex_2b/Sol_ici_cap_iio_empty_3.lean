-- Prove2me | solution 3 for ici_cap_iio_empty
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:44:46.28415+00:00
-- url     : https://prove2.me/submissions/55c96aa7-6abd-40e1-a7a7-b243696e93d5

import Mathlib
import Definitions.hex_fc.hex_ea.Def_OneMfld_ClassifyInterval
set_option autoImplicit true
open Function
open Set
theorem solution (y : Real) : (Ici y ∩ Iio y) = ∅ := by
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
  | (try unfold Ici; try unfold Iio; first | rfl | simp_all | ring | omega | grind | aesop)
