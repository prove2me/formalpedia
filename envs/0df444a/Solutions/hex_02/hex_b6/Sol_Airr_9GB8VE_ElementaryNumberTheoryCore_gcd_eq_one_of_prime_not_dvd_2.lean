-- Prove2me | solution 2 for Airr_9GB8VE.ElementaryNumberTheoryCore.gcd_eq_one_of_prime_not_dvd
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:57:10.70742+00:00
-- url     : https://prove2.me/submissions/76b22d87-cf77-4686-bc87-aa7efb9481f8

import Definitions.hex_cc.hex_24.Def_ElementaryNumberTheoryCore_9GB8VE

open Airr_9GB8VE.ElementaryNumberTheoryCore Airr_9GB8VE.ElementaryNumberTheoryCore.RatQ Airr_9GB8VE ElementaryNumberTheoryCore RatQ

theorem solution {p a : Nat} (hp : IsPrime p) (hnd : ¬(p ∣ a)) :
    Nat.gcd p a = 1 := by
  rcases hp.2 (Nat.gcd p a) (Nat.gcd_dvd_left p a) with h1 | hp'
  · exact h1
  · exfalso
    apply hnd
    rw [← hp']
    exact Nat.gcd_dvd_right p a
