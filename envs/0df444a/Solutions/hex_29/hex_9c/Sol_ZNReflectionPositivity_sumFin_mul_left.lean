-- Prove2me | solution 1 for ZNReflectionPositivity.sumFin_mul_left
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:21:35.966934+00:00
-- url     : https://prove2.me/submissions/4872b898-cd81-47de-ab07-df22e5093bce

import Definitions.hex_01.hex_2b.Def_ZNReflectionPositivity_87VTQH

open ZNReflectionPositivity

theorem solution (n : Nat) (c : Int) (f : Fin n → Int) :
    sumFin n (fun i => c * f i) = c * sumFin n f := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih =>
    simp only [sumFin, ih]
    rw [Int.mul_add]
