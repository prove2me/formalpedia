-- Prove2me | solution 1 for OV96.choose_self
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T20:16:03.727242+00:00
-- url     : https://prove2.me/submissions/99e5fbeb-ab00-4676-9e14-4793239b938e

import Definitions.hex_e7.hex_20.Def_OV96CompoundAdjugateResistanceImmanant_9A8TP6

open OV96

theorem solution (n : Nat) : choose n n = 1 := by
  have h2 : ∀ a b : Nat, a < b → choose a b = 0 := by
    intro a; induction a with
    | zero => intro b hb; cases b with
      | zero => omega
      | succ b => rfl
    | succ a iha => intro b hb; cases b with
      | zero => omega
      | succ b => show choose a b + choose a (b+1) = 0; rw [iha b (by omega), iha (b+1) (by omega)]
  induction n with
  | zero => rfl
  | succ n ih =>
    show choose n n + choose n (n + 1) = 1
    rw [ih, h2 n (n+1) (by omega)]
