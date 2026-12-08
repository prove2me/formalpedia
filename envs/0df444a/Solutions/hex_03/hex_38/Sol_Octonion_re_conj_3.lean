-- Prove2me | solution 3 for Octonion.re_conj
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:29:46.061812+00:00
-- url     : https://prove2.me/submissions/f1ba4bcd-72a3-4541-9e2c-2162b3039934

import Definitions.hex_4e.hex_78.Def_CompositionAlgebras_Octonions
import Definitions.hex_60.hex_6f.Def_CompositionAlgebras_OctonionTrace
set_option autoImplicit true
open Octonion
theorem solution (x : Octonion) : re (conj x) = re x := by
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
  | (try unfold conj; first | rfl | ring | abel | norm_num | simp_all | grind)
