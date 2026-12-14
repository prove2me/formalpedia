-- Prove2me | solution 2 for ULHC.Edge.q_h
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:17:47.396804+00:00
-- url     : https://prove2.me/submissions/7df0b57c-6a80-4e7e-8490-99a43e4d42a1

import Mathlib
import Definitions.hex_d0.hex_0c.Def_ULHC_Grid
set_option autoImplicit true
open ULHC
theorem solution (p : Pt) : (Edge.mk .h p).q = (p.1 + 1, p.2) := by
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
  | (try unfold Edge.mk; first | rfl | ring | abel | norm_num | simp_all | grind)
