-- Prove2me | solution 2 for SquareMaximality.Boundary.ofNatPoint_snd
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:51:20.477977+00:00
-- url     : https://prove2.me/submissions/3e39c52b-42fa-4647-8831-7ea7c050ab09

import Mathlib
import Definitions.hex_a9.hex_05.Def_SquareMaximality_Boundary_Windows2D
import Definitions.hex_cf.hex_89.Def_SquareMaximality_Boundary_Degenerate
import Definitions.hex_30.hex_be.Def_SquareMaximality_Boundary_Encoding
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
theorem solution (z : LatticePoint) : (ofNatPoint z).2 = (z.2 : ℤ) := by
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
