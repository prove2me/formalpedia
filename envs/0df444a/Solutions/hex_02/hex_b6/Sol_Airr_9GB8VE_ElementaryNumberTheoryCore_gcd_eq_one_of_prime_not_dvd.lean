-- Prove2me | solution 1 for Airr_9GB8VE.ElementaryNumberTheoryCore.gcd_eq_one_of_prime_not_dvd
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T05:53:37.440664+00:00
-- url     : https://prove2.me/submissions/1eb0d3d3-7f21-4912-a105-456025736d9c

import Definitions.hex_cc.hex_24.Def_ElementaryNumberTheoryCore_9GB8VE

open Airr_9GB8VE.ElementaryNumberTheoryCore Airr_9GB8VE.ElementaryNumberTheoryCore.RatQ Airr_9GB8VE ElementaryNumberTheoryCore RatQ

theorem solution {p a : Nat} (hp : IsPrime p) (hnd : ¬(p ∣ a)) :
    Nat.gcd p a = 1 := by
  rcases hp.2 _ (Nat.gcd_dvd_left p a) with h | h
  · exact h
  · exact absurd (h ▸ Nat.gcd_dvd_right p a) hnd
