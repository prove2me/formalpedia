-- Prove2me | solution 1 for WoodallGCD.rho_two_exact_threshold
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T01:53:27.539943+00:00
-- url     : https://prove2.me/submissions/66ca1a86-8aa1-4bc7-939d-6b46e50d3aaa

import Definitions.hex_79.hex_35.Def_WoodallGCDChainClosure_87PTWT
import Theorems.hex_40.hex_13.Thm_WoodallGCD_phiZ_rho_two

open WoodallGCD

theorem solution (τ : Nat) (hτ : τ ≥ 3) :
    phiZChain τ 2 < 0 ↔ τ ≥ 6 := by
  rw [phiZ_rho_two τ hτ]
  constructor
  · intro h; omega
  · intro h; omega
