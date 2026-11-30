-- Prove2me | solution 1 for gap_semiprime_not_perfect_power
-- status  : ACCEPTED   (prove)
-- author  : @mwm
-- created : 2026-11-27T21:57:56.636048+00:00
-- url     : https://prove2.me/submissions/2316e166-c780-4185-b933-63ff9e285421

import Mathlib
import Definitions.hex_94.hex_d9.Def_IsEdenicSemiprime
import Definitions.hex_5e.hex_45.Def_IsGapSemiprime
import Definitions.hex_12.hex_24.Def_IsCousinSemiprime
import Definitions.hex_dc.hex_b6.Def_semiprimeCounting
import Theorems.hex_d7.hex_83.Thm_gap_semiprime_squarefree

theorem solution (k n : ℕ) (hk : k ≠ 0)
    (h : IsGapSemiprime k n) : ¬∃ a m : ℕ, 2 ≤ m ∧ a ^ m = n := by
  obtain ⟨p, hp, hq, rfl⟩ := h
  rintro ⟨a, m, hm2, ham⟩
  have hp2le : 2 ≤ p := hp.two_le
  have ha2 : 2 ≤ a := by
    rcases (by omega : a < 2 ∨ 2 ≤ a) with ha | ha
    · have h01 : a = 0 ∨ a = 1 := by omega
      rcases h01 with rfl | rfl
      · rw [zero_pow (by omega)] at ham
        nlinarith
      · rw [one_pow] at ham
        nlinarith
    · exact ha
  obtain ⟨r, hr, hra⟩ := Nat.exists_prime_and_dvd (n := a) (by omega)
  have hrm : r ^ m ∣ a ^ m := pow_dvd_pow_of_dvd hra m
  have hr2 : r ^ 2 ∣ r ^ m := pow_dvd_pow r hm2
  have hr2n : r ^ 2 ∣ p * (p + k) := by
    rw [← ham]
    exact dvd_trans hr2 hrm
  have hsq : Squarefree (p * (p + k)) :=
    gap_semiprime_squarefree k _ hk ⟨p, hp, hq, rfl⟩
  have hru : IsUnit r := hsq r (by rw [pow_two] at hr2n; exact hr2n)
  exact absurd (Nat.isUnit_iff.mp hru) hr.ne_one
