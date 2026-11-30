-- Prove2me | solution 1 for Nikodym.odd_nth_prime
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:00:50.489911+00:00
-- url     : https://prove2.me/submissions/1d203826-4c2f-49b1-a83a-5d9361efa2b5

import Mathlib
import Definitions.hex_ed.hex_ab.Def_Nikodym_Construction_Arith

set_option autoImplicit true
open Nikodym
open Real
namespace Nikodym
theorem _root_.solution {n : ℕ} (hn : 0 < n) : Odd (Nat.nth Nat.Prime n) := by
  refine (Nat.prime_nth_prime n).odd_of_ne_two ?_
  intro h
  have hlt : Nat.nth Nat.Prime 0 < Nat.nth Nat.Prime n :=
    (Nat.nth_lt_nth Nat.infinite_setOf_prime).2 hn
  rw [Nat.nth_prime_zero_eq_two, h] at hlt
  exact (lt_irrefl _ hlt).elim
end Nikodym
