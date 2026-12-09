-- Prove2me | solution 1 for CartesianWedgeSNF.thm2_complete_coprime
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:22:11.341519+00:00
-- url     : https://prove2.me/submissions/4b712856-a114-467a-89eb-f4bbc3b179f2

import Definitions.hex_34.hex_6b.Def_CartesianWedgeSNFCore_9J9VK6

open CartesianWedgeSNF

theorem solution (n : Nat) (hn : n ≥ 1) :
    Nat.Coprime n (n - 1) := by
  rw [Nat.Coprime]
  have hd1 : Nat.gcd n (n - 1) ∣ n := Nat.gcd_dvd_left _ _
  have hd2 : Nat.gcd n (n - 1) ∣ (n - 1) := Nat.gcd_dvd_right _ _
  have hsub : Nat.gcd n (n - 1) ∣ (n - (n - 1)) := Nat.dvd_sub hd1 hd2
  have hone : n - (n - 1) = 1 := by omega
  rw [hone] at hsub
  exact Nat.dvd_one.mp hsub
