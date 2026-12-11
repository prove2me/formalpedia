-- Prove2me | solution 2 for Airr_8SKAEV.char3_snf_plateau_balance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:52:14.238463+00:00
-- url     : https://prove2.me/submissions/96a64d1b-e9b2-4442-9bee-c9366763255d

import Definitions.hex_19.hex_22.Def_PaleyPeisertDistanceSNFCore_8SKAEV

open Airr_8SKAEV

theorem solution (q mu0 mu1 mu2 : Nat)
    (hcnt : mu0 + mu1 + mu2 + 1 = q)
    (hval : mu1 + 2 * mu2 + 3 = q) :
    mu2 + 2 = mu0 ∧ mu1 + 2 * mu0 = q + 1 := by
  have h1 : mu2 + 2 = mu0 := by
    have heq : mu0 + mu1 + mu2 + 1 = mu1 + 2 * mu2 + 3 := by rw [hcnt, hval]
    have h2 : mu2 + 2 + (mu1 + mu2 + 1) = mu0 + (mu1 + mu2 + 1) := by
      calc mu2 + 2 + (mu1 + mu2 + 1) = mu1 + 2 * mu2 + 3 := by
            rw [Nat.two_mul]; simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
        _ = mu0 + mu1 + mu2 + 1 := heq.symm
        _ = mu0 + (mu1 + mu2 + 1) := by simp only [Nat.add_assoc]
    exact Nat.add_right_cancel h2
  have h2 : mu1 + 2 * mu0 = q + 1 := by
    rw [← h1]
    have heq : mu1 + 2 * (mu2 + 2) = (mu1 + 2 * mu2 + 3) + 1 := by
      rw [Nat.mul_add]
      simp only [Nat.add_assoc]
    rw [heq, hval]
  exact ⟨h1, h2⟩
