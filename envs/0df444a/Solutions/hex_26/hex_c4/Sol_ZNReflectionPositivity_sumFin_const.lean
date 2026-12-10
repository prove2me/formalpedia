-- Prove2me | solution 1 for ZNReflectionPositivity.sumFin_const
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:24:02.125787+00:00
-- url     : https://prove2.me/submissions/c11e58dc-7c83-4861-8e53-6c03968daf38

import Definitions.hex_01.hex_2b.Def_ZNReflectionPositivity_87VTQH

open ZNReflectionPositivity

theorem solution (N : Nat) (a : Int) : sumFin N (fun _ => a) = (N : Int) * a := by
  induction N with
  | zero => simp [sumFin]
  | succ m ih =>
    simp only [sumFin, ih]
    have hm : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
    rw [hm]; grind
