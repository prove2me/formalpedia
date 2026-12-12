-- Prove2me | solution 1 for Airr_9S1RQJ.SchurGramHouseholderPEnergy.thm2_dim3_miracle_cancel
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:01:33.347191+00:00
-- url     : https://prove2.me/submissions/6d759c8b-cb2e-4ef3-9c51-f1adda779ac7

import Definitions.hex_8b.hex_0a.Def_SchurGramHouseholderPEnergy_9S1RQJ

open Airr_9S1RQJ.SchurGramHouseholderPEnergy Airr_9S1RQJ SchurGramHouseholderPEnergy

theorem solution (tau z S : Int) :
    S * (tau * tau + S * tau + z) + (S - tau) * (S * tau + 2 * z)
      - 2 * (S - tau) * (tau * tau + S * tau + z) = 2 * tau * tau * tau + S * z := by
  have e1 : (S - tau) * (S * tau + 2 * z) =
      S * (S * tau) + 2 * (S * z) - tau * (S * tau) - 2 * (tau * z) := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add]
    have a1 : S * (2 * z) = 2 * (S * z) := by ac_rfl
    have a2 : tau * (2 * z) = 2 * (tau * z) := by ac_rfl
    omega
  have e2 : (S - tau) * (tau * tau + S * tau + z) =
      S * (tau * tau) + S * (S * tau) + S * z
      - tau * tau * tau - tau * (S * tau) - tau * z := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_add, Int.mul_assoc]
    omega
  have e3 : S * (tau * tau) = tau * (S * tau) := by ac_rfl
  have e4 : 2 * tau * tau * tau = 2 * (tau * tau * tau) := by ac_rfl
  rw [Int.mul_add, Int.mul_add, e1, Int.mul_assoc 2 (S - tau), e2, e3, e4]
  omega
