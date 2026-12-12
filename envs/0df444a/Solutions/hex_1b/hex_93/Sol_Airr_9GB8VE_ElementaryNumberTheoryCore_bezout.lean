-- Prove2me | solution 1 for Airr_9GB8VE.ElementaryNumberTheoryCore.bezout
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T05:56:28.720191+00:00
-- url     : https://prove2.me/submissions/4deb9c95-e0a2-419f-9d73-21724cf70bc5

import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Ring
import Definitions.hex_cc.hex_24.Def_ElementaryNumberTheoryCore_9GB8VE

open Airr_9GB8VE.ElementaryNumberTheoryCore Airr_9GB8VE.ElementaryNumberTheoryCore.RatQ Airr_9GB8VE ElementaryNumberTheoryCore RatQ

theorem solution (a b : Nat) : ∃ u v : Int, (Nat.gcd a b : Int) = u * a + v * b := by
  refine ⟨Nat.gcdA a b, Nat.gcdB a b, ?_⟩
  rw [Nat.gcd_eq_gcd_ab a b]; ring
