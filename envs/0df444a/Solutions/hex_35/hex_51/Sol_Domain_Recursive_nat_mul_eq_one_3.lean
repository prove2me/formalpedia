-- Prove2me | solution 3 for Domain.Recursive.nat_mul_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:27:18.356045+00:00
-- url     : https://prove2.me/submissions/8b1ce538-be78-4ad9-9aae-e98617b4b82f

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
theorem solution {a b : ℕ} : a * b = 1 ↔ a = 1 ∧ b = 1 := by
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
