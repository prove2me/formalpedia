-- Prove2me | solution 3 for Domain.Recursive.isOne_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:38:24.005252+00:00
-- url     : https://prove2.me/submissions/3217b071-1793-4b06-bc2e-43ce4e92b076

import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.List.Basic
import Mathlib.Computability.Partrec
import Mathlib.Tactic.Ring
import Definitions.hex_70.hex_0a.Def_Scott1980_Neighborhood_Exercise722Regular
import Definitions.hex_0c.hex_5b.Def_Scott1980_Neighborhood_Exercise722Decide
import Definitions.hex_ae.hex_f5.Def_Scott1980_Neighborhood_Exercise722Equiv
import Definitions.hex_0f.hex_08.Def_Scott1980_Neighborhood_Recursive
set_option autoImplicit true
open Domain Domain.Recursive
theorem solution : isOne 1 = 1 := by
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
  | (try unfold isOne; first | rfl | simp_all | ring | omega | grind | aesop)
