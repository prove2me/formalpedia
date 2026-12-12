-- Prove2me | solution 1 for Airr_9GB8VE.ElementaryNumberTheoryCore.strip_prime_factor
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T05:58:35.129469+00:00
-- url     : https://prove2.me/submissions/0f6c2616-f4c2-46e1-8d8c-5964a564da98

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.GCD.Basic
import Definitions.hex_cc.hex_24.Def_ElementaryNumberTheoryCore_9GB8VE

open Airr_9GB8VE.ElementaryNumberTheoryCore Airr_9GB8VE.ElementaryNumberTheoryCore.RatQ Airr_9GB8VE ElementaryNumberTheoryCore RatQ

theorem solution {p k : Nat} (hp : IsPrime p) (hk : 1 ≤ k) (hpk : p ∣ k) :
    ∃ e m, 1 ≤ e ∧ 1 ≤ m ∧ ¬(p ∣ m) ∧ k = p ^ e * m := by
  have hp2 : Nat.Prime p := by
    refine Nat.prime_def_lt.mpr ⟨hp.1, fun k hk hkd => ?_⟩
    rcases hp.2 k hkd with h | h
    · exact h
    · omega
  have hk0 : k ≠ 0 := by omega
  obtain ⟨e, m, hm, hkm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk0 p hp2.ne_one
  refine ⟨e, m, ?_, ?_, hm, hkm⟩
  · rcases Nat.eq_zero_or_pos e with rfl | h
    · exfalso; apply hm; simpa [hkm] using hpk
    · exact h
  · rcases Nat.eq_zero_or_pos m with rfl | h
    · simp at hkm; omega
    · exact h
