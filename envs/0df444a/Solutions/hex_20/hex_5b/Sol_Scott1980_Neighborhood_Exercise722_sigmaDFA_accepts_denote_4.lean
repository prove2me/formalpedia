-- Prove2me | solution 4 for Scott1980.Neighborhood.Exercise722.sigmaDFA_accepts_denote
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:31:29.283325+00:00
-- url     : https://prove2.me/submissions/d4e684aa-d5e8-465a-a4b4-94422d7c99e1

import Definitions.hex_70.hex_0a.Def_Scott1980_Neighborhood_Exercise722Regular
import Mathlib.Computability.DFA
import Mathlib.Data.Fintype.Option
import Definitions.hex_41.hex_65.Def_Scott1980_Neighborhood_Exercise722DFA
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise722
open scoped Computability
theorem solution : sigmaDFA.accepts = denote .sigma := by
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
  | (try unfold sigmaDFA.accepts; try unfold denote; try unfold sigma; first | rfl | ring | abel | norm_num | simp_all | grind)
