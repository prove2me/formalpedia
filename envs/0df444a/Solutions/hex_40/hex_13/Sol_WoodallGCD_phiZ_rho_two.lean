-- Prove2me | solution 1 for WoodallGCD.phiZ_rho_two
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:47:50.700646+00:00
-- url     : https://prove2.me/submissions/cc2d5122-f78e-4dfa-b7e8-cac7fd63439f

import Definitions.hex_79.hex_35.Def_WoodallGCDChainClosure_87PTWT
import Theorems.hex_4f.hex_7a.Thm_WoodallGCD_gcd_odd_of_odd_left

open WoodallGCD

theorem solution (τ : Nat) (hτ : τ ≥ 3) :
    phiZChain τ 2 = 2 - ((τ / 2 : Nat) : Int) := by
  unfold phiZChain gcdNum
  have hq : 1 / τ = 0 := Nat.div_eq_of_lt (by omega)
  by_cases hτe : τ % 2 = 0
  · have hg : Nat.gcd τ 2 = 2 := by
      rw [Nat.gcd_comm]
      exact Nat.gcd_eq_left (Nat.dvd_of_mod_eq_zero hτe)
    simp only [hg, hq]
    omega
  · have hgo : Nat.gcd τ 2 % 2 = 1 := gcd_odd_of_odd_left (by omega)
    have hle : Nat.gcd τ 2 ≤ 2 := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right τ 2)
    have hg : Nat.gcd τ 2 = 1 := by omega
    simp only [hg, hq]
    omega
