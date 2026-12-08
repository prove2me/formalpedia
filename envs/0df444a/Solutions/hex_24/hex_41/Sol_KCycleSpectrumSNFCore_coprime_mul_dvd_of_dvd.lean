-- Prove2me | solution 1 for KCycleSpectrumSNFCore.coprime_mul_dvd_of_dvd
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T16:51:05.874728+00:00
-- url     : https://prove2.me/submissions/d47461fd-b085-4466-a7d4-75597ed0fe62

import Definitions.hex_d5.hex_33.Def_KCycleSpectrumSNFCore_82Y85R

open KCycleSpectrumSNFCore

theorem solution {a b n : Nat} (hcop : Nat.gcd a b = 1) (ha : a ∣ n) (hb : b ∣ n) :
    a * b ∣ n := by
  have h1 : a * b ∣ n * b := Nat.mul_dvd_mul_right ha b
  have h2 : a * b ∣ a * n := Nat.mul_dvd_mul_left a hb
  have h2' : a * b ∣ n * a := by rw [Nat.mul_comm n a]; exact h2
  have hg : a * b ∣ Nat.gcd (n * a) (n * b) := Nat.dvd_gcd h2' h1
  rw [Nat.gcd_mul_left n a b, hcop, Nat.mul_one] at hg
  exact hg
