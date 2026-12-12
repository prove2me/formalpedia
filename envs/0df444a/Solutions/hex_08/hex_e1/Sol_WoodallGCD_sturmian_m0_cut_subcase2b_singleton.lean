-- Prove2me | solution 1 for WoodallGCD.sturmian_m0_cut_subcase2b_singleton
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:51:52.075848+00:00
-- url     : https://prove2.me/submissions/33630325-1412-4538-a524-562f63ce81cd

import Definitions.hex_79.hex_35.Def_WoodallGCDChainClosure_87PTWT

open WoodallGCD

theorem solution (τ ρ : Nat) (_hτ : τ ≥ 3) (hρ : ρ ≥ 1) :
    ρ - τ * ((ρ - 1) / τ) ≥ 1 := by
  have h1 : τ * ((ρ - 1) / τ) ≤ ρ - 1 := Nat.mul_div_le (ρ - 1) τ
  omega
