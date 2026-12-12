-- Prove2me | solution 1 for ImmanantMatching.weight2_tilde_disc_strictly_negative
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T23:57:21.195436+00:00
-- url     : https://prove2.me/submissions/9a5f4311-427b-48fa-bcde-98ac4267ffd6

import Definitions.hex_57.hex_0f.Def_ImmanantMatching_9Z9V4G
import Mathlib

open ImmanantMatching

theorem key (s c : Nat) (hs : s ≥ 1) (hc : 2 * c = s * (s + 1)) :
    (c + 4) / 2 * (2 * s - 1) * (c + 4 - 2) * (c + 4 - 3) < ((c + 4) / 2 - 1) * (2 * s + 1) * (c + 4) * (c + 4 - 1) := by
  obtain ⟨m, hm⟩ : ∃ m, m = (c + 4) / 2 := ⟨_, rfl⟩
  have hm1 : 2 * m = c + 4 ∨ 2 * m + 1 = c + 4 := by omega
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  have hc1 : c ≥ 1 := by nlinarith
  have hm2 : m ≥ 2 := by omega
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  rw [← hm]
  have e1 : 2 * (s' + 1) - 1 = 2 * s' + 1 := by omega
  have e2 : c' + 1 + 4 - 2 = c' + 3 := by omega
  have e3 : c' + 1 + 4 - 3 = c' + 2 := by omega
  have e4 : c' + 1 + 4 - 1 = c' + 4 := by omega
  have e5 : m' + 2 - 1 = m' + 1 := by omega
  have e6 : c' + 1 + 4 = c' + 5 := by omega
  rw [e1, e2, e3, e4, e5, e6]
  have e7 : 2 * (s' + 1) + 1 = 2 * s' + 3 := by omega
  rw [e7]
  have hm1' : 2 * m' + 4 = c' + 5 ∨ 2 * m' + 5 = c' + 5 := by omega
  zify at *
  rcases hm1' with h | h <;>
  nlinarith [sq_nonneg (s':ℤ), sq_nonneg (m':ℤ), mul_nonneg (Int.natCast_nonneg s') (Int.natCast_nonneg m'), mul_nonneg (Int.natCast_nonneg c') (Int.natCast_nonneg m'), mul_nonneg (Int.natCast_nonneg c') (Int.natCast_nonneg s')]

theorem solution (s : Nat) (hs : s ≥ 1) :
    let n := coreSize s + 4
    let m := n / 2
    m * (2 * s - 1) * (n - 2) * (n - 3) < (m - 1) * (2 * s + 1) * n * (n - 1) := by
  intro n m
  have hc : 2 * coreSize s = s * (s + 1) := by
    unfold coreSize
    have : 2 ∣ s * (s + 1) := Nat.even_mul_succ_self s |>.two_dvd
    omega
  exact key s (coreSize s) hs hc
