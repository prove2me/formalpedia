-- Prove2me | solution 1 for LefebvreVariations.lehmer_three_dvd_fourteen
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T02:24:42.425968+00:00
-- url     : https://prove2.me/submissions/6ff63809-e619-4bb9-9aa7-4482ce983310

import Mathlib
import Theorems.hex_64.hex_0e.Thm_LehmerTotient_cohen_hagis_bound

set_option autoImplicit false

theorem solution {n : Nat} (hn : 1 < n) (hcomp : ¬ Nat.Prime n)
    (h3 : 3 ∣ n) (h : Nat.totient n ∣ n - 1) :
    14 ≤ (Nat.primeFactors n).card :=
  LehmerTotient.cohen_hagis_bound hn hcomp h
