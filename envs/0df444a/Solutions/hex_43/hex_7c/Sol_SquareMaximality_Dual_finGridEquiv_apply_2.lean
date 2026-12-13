-- Prove2me | solution 2 for SquareMaximality.Dual.finGridEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:58:21.120323+00:00
-- url     : https://prove2.me/submissions/918e51c8-238e-4475-9465-164925b8e1b1

import Mathlib
import Definitions.hex_3a.hex_9a.Def_SquareMaximality_Dual_Vacancies
import Definitions.hex_30.hex_be.Def_SquareMaximality_Boundary_Encoding
import Definitions.hex_2e.hex_82.Def_SquareMaximality_Dual_Encoding
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
theorem solution (R S : ℕ) (p : Fin (R + 1) × Fin (S + 1)) :
    (finGridEquiv R S p).1 = finPoint p := by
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
  | (try unfold finGridEquiv; try unfold finPoint; first | rfl | simp_all | ring | omega | grind | aesop)
