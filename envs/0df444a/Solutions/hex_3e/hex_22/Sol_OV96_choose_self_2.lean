-- Prove2me | solution 2 for OV96.choose_self
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:17:10.528764+00:00
-- url     : https://prove2.me/submissions/83aa4e28-ff11-4f6e-9756-3a1e0b7d8245

import Definitions.hex_e7.hex_20.Def_OV96CompoundAdjugateResistanceImmanant_9A8TP6

open OV96

theorem solution (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hgt : ∀ a b, a < b → choose a b = 0 := by
      intro a
      induction a with
      | zero => intro b hb; cases b with | zero => omega | succ b' => rfl
      | succ a' iha =>
        intro b hb
        cases b with
        | zero => omega
        | succ b' =>
          simp only [choose]
          have h1 := iha b' (by omega)
          have h2 := iha (b' + 1) (by omega)
          omega
    simp only [choose, ih, hgt k (k + 1) (by omega)]
