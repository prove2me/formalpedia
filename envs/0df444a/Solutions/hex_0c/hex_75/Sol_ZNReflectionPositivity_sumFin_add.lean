-- Prove2me | solution 1 for ZNReflectionPositivity.sumFin_add
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:21:19.166413+00:00
-- url     : https://prove2.me/submissions/3c43cad5-8470-4a16-b9c1-fd82f8f28be1

import Definitions.hex_01.hex_2b.Def_ZNReflectionPositivity_87VTQH

open ZNReflectionPositivity

theorem solution (n : Nat) (f g : Fin n → Int) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih =>
    simp only [sumFin, ih]
    omega
