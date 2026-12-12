-- Prove2me | solution 1 for Airr_9GB8VE.ElementaryNumberTheoryCore.dvd_of_dvd_prime_pow_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T05:57:35.553999+00:00
-- url     : https://prove2.me/submissions/e508c831-f138-416a-9038-73b4aa9e0c94

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.GCD.Basic
import Definitions.hex_cc.hex_24.Def_ElementaryNumberTheoryCore_9GB8VE

open Airr_9GB8VE.ElementaryNumberTheoryCore Airr_9GB8VE.ElementaryNumberTheoryCore.RatQ Airr_9GB8VE ElementaryNumberTheoryCore RatQ

theorem solution {p e m d : Nat} (hp : IsPrime p) (hnd : ¬(p ∣ d))
    (hdvd : d ∣ p ^ e * m) : d ∣ m := by
  have hp2 : Nat.Prime p := by
    refine Nat.prime_def_lt.mpr ⟨hp.1, fun k hk hkd => ?_⟩
    rcases hp.2 k hkd with h | h
    · exact h
    · omega
  have : Nat.Coprime d (p ^ e) := Nat.Coprime.pow_right _ ((Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp2).mpr hnd)))
  exact this.dvd_of_dvd_mul_left hdvd
