-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a296141
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T12:57:33.240482+00:00
-- url     : https://prove2.me/submissions/26f46d34-6745-48fb-9d50-8b77c8bd0521

import Mathlib
import Definitions.hex_63.hex_b4.Def_Sublemma_Rem_oeis_a296141

set_option autoImplicit false

open Problem

open Problem

-- a_step is the merged proof's (by @iakovnv); its closed forms on 4m+r are replaced by the
-- second difference below, so the recurrence is D(p+8) - 2 D(p+4) + D(p) = 0 for D(p) = a(p+1) - a(p).
theorem OMA.A296141.a_step (n : ℕ) :
    a (n + 2) = a n + ((n + 1) / 2) * ((n + 3 - (n + 1) / 2) % 2) := by
  unfold Problem.a
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0; simp
  · have e1 : (n + 2 - 1) / 2 = (n - 1) / 2 + 1 := by omega
    rw [e1, Finset.sum_Icc_succ_top (by omega)]
    have e2 : (n - 1) / 2 + 1 = (n + 1) / 2 := by omega
    have e3 : (n + 2 - ((n - 1) / 2 + 1) + 1) % 2 = (n + 3 - (n + 1) / 2) % 2 := by omega
    rw [e3, e2]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_Icc] at hi
    have e4 : (n + 2 - i + 1) % 2 = (n - i + 1) % 2 := by omega
    rw [e4]

-- a(p+5) - a(p+4) - a(p+1) + a(p) = ±1 depends only on p mod 4, via a_step at p, p+1, p+2, p+3
theorem OMA.A296141.key (p : ℕ) :
    (a (p + 5) : ℤ) - a (p + 4) - a (p + 1) + a p = if p % 4 = 3 then -1 else 1 := by
  have := OMA.A296141.a_step p; have := OMA.A296141.a_step (p + 1)
  have := OMA.A296141.a_step (p + 2); have := OMA.A296141.a_step (p + 3)
  have H (x y : ℕ) : x * (y % 2) = if y % 2 = 1 then x else 0 := by
    rcases Nat.mod_two_eq_zero_or_one y with h | h <;> simp [h]
  simp only [H, add_assoc, Nat.reduceAdd] at *
  split_ifs at * <;> omega

theorem solution : ∀ n : ℕ, 9 < n →
    (a n : ℤ) = a (n - 1) + 2 * a (n - 4) - 2 * a (n - 5) - a (n - 8) + a (n - 9) := by
  intro n hn
  obtain ⟨p, rfl⟩ : ∃ p, n = p + 9 := ⟨n - 9, by omega⟩
  have := OMA.A296141.key p; have := OMA.A296141.key (p + 4)
  simp only [add_assoc, Nat.reduceAdd, Nat.reduceSubDiff] at *
  split_ifs at * <;> omega
