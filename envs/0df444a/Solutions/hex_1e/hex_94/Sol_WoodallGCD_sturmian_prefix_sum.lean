-- Prove2me | solution 1 for WoodallGCD.sturmian_prefix_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:50:22.340605+00:00
-- url     : https://prove2.me/submissions/2aee3057-c88c-412f-8636-555f224fe7b8

import Definitions.hex_79.hex_35.Def_WoodallGCDChainClosure_87PTWT

open WoodallGCD

theorem solution (τ ρ k : Nat) (_hτ : τ ≥ 3) (_hρ : ρ ≥ 1) :
    sumNat k (sturmD τ ρ) = k * ((ρ - 1) / τ) + (k * (ρ - ((ρ - 1) / τ) * τ)) / τ := by
  induction k with
  | zero => simp [sumNat]
  | succ m ih =>
    simp only [sumNat, ih, sturmD]
    have hmono : (m * (ρ - (ρ - 1) / τ * τ)) / τ ≤ ((m + 1) * (ρ - (ρ - 1) / τ * τ)) / τ :=
      Nat.div_le_div_right (by rw [Nat.add_mul, Nat.one_mul]; omega)
    have hmul : (m + 1) * ((ρ - 1) / τ) = m * ((ρ - 1) / τ) + (ρ - 1) / τ := by
      rw [Nat.add_mul, Nat.one_mul]
    rw [hmul, Nat.add_sub_assoc hmono]
    omega
