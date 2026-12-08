-- Prove2me | solution 3 for HodgeChi.quintica_chi_menos_200
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:21:08.507561+00:00
-- url     : https://prove2.me/submissions/c9fb53d5-67c4-4b3d-a83d-a9f172709ff2

import Mathlib.Tactic
import Definitions.hex_8b.hex_5f.Def_HodgeMathlib
set_option autoImplicit true
open HodgeChi
theorem solution :
    (10 * 5 - 10 * 5 ^ 2 + 5 * 5 ^ 3 - 5 ^ 4 : ℤ) = -200 := by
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
