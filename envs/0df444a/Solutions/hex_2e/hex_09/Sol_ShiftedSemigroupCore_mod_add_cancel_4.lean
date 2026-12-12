-- Prove2me | solution 4 for ShiftedSemigroupCore.mod_add_cancel
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:02:23.188109+00:00
-- url     : https://prove2.me/submissions/cc07bc2c-2e8f-4007-aa3a-ceca81c7ef12

import Definitions.hex_be.hex_69.Def_ShiftedSemigroupCore_9RP8T2

open ShiftedSemigroupCore

theorem solution {a b c : Nat} (hc : 0 < c) (h : (a + b) % c = a % c) :
    b % c = 0 := by
  have ha := Nat.div_add_mod a c
  have hb := Nat.div_add_mod b c
  have hab := Nat.div_add_mod (a + b) c
  have hr_lt : b % c < c := Nat.mod_lt b hc
  -- c * ((a + b) / c) = c * (a / c) + c * (b / c) + b % c
  have hdiff : c * ((a + b) / c) = c * (a / c + b / c) + b % c := by
    rw [Nat.mul_add]; omega
  -- So b % c is a multiple of c less than c, hence 0!
  have hge : a / c + b / c ≤ (a + b) / c := by
    cases Nat.lt_or_ge ((a + b) / c) (a / c + b / c) with
    | inr hle => exact hle
    | inl hgt =>
      have h1 : c * ((a + b) / c + 1) ≤ c * (a / c + b / c) := Nat.mul_le_mul_left c hgt
      rw [Nat.mul_add, Nat.mul_one] at h1
      omega
  have hmul : c * ((a + b) / c - (a / c + b / c)) = b % c := by
    have h1 : c * ((a + b) / c - (a / c + b / c)) + c * (a / c + b / c) = c * ((a + b) / c) := by
      rw [← Nat.mul_add]; congr 1; omega
    omega
  cases Nat.eq_zero_or_pos ((a + b) / c - (a / c + b / c)) with
  | inl hz => rw [hz, Nat.mul_zero] at hmul; exact hmul.symm
  | inr hp =>
    have h1 : c * 1 ≤ c * ((a + b) / c - (a / c + b / c)) := Nat.mul_le_mul_left c hp
    rw [Nat.mul_one] at h1
    omega
