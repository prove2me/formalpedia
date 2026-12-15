-- Prove2me | solution 1 for ElliottHalberstam.E_le_succ
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:25:23.555821+00:00
-- url     : https://prove2.me/submissions/2a067f93-45c4-4f2e-80d4-c5604b9c3198

import Mathlib
import Definitions.hex_c6.hex_64.Def_EH_PrimeGapsBridge

open Finset Real
open ElliottHalberstam
theorem solution (n q : ℕ) : E n q ≤ n + 1 := by
  have hπ : (Nat.primeCounting n : ℝ) ≤ n + 1 := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    have : #(Nat.primesLE n) ≤ #(range (n + 1)) := by
      refine card_le_card fun p hp ↦ ?_
      rw [Nat.mem_primesLE] at hp
      exact mem_range.2 (by omega)
    rw [card_range] at this
    exact_mod_cast this
  refine Real.iSup_le (fun a ↦ ?_) (by positivity)
  have h1 : (primeCountingMod n q a : ℝ) ≤ Nat.primeCounting n := by
    rw [← Nat.primesLE_card_eq_primeCounting, primeCountingMod]
    exact_mod_cast card_filter_le _ _
  have h0 : (0 : ℝ) ≤ primeCountingMod n q a := Nat.cast_nonneg _
  have hφ : (0 : ℝ) ≤ (Nat.primeCounting n : ℝ) / q.totient := by positivity
  have h2 : (Nat.primeCounting n : ℝ) / q.totient ≤ Nat.primeCounting n := by
    rcases Nat.eq_zero_or_pos q.totient with h | h
    · rw [h, Nat.cast_zero, div_zero]; positivity
    · exact div_le_self (by positivity) (by exact_mod_cast h)
  rw [abs_le]
  constructor <;> linarith
