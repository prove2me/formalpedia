-- Prove2me | solution 2 for Domain.Recursive.RecDecidable.of_zero_one_char
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T19:33:44.225489+00:00
-- url     : https://prove2.me/submissions/5bb08190-a604-459a-a600-612b9d8ca832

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
theorem solution {p : ℕ → Prop} {f : ℕ → ℕ} (hf : Nat.Primrec f)
    (_h01 : ∀ n, f n = 0 ∨ f n = 1) (hfe : ∀ n, p n ↔ f n = 1) : RecDecidable p := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold RecDecidable; first | tauto | simp_all | grind | aesop)
