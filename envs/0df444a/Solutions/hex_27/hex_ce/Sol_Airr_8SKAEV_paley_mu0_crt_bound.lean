-- Prove2me | solution 1 for Airr_8SKAEV.paley_mu0_crt_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:52:48.103011+00:00
-- url     : https://prove2.me/submissions/43ccf130-138b-40ee-bd4b-2d6af13b6389

import Definitions.hex_19.hex_22.Def_PaleyPeisertDistanceSNFCore_8SKAEV

open Airr_8SKAEV

theorem solution (p r : Nat) (hp : p ≥ 3) (hodd : p % 2 = 1) (hr : r ≥ 2) :
    2 * (((p + 1) / 2) ^ r) + 1 ≤ p ^ r := by
  induction r with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => omega
    | succ m =>
      cases m with
      | zero =>
        have hstep : 2 * (((p + 1) / 2) * ((p + 1) / 2)) + 1 ≤ p * p := by
          have ha_le : (p + 1) / 2 ≤ p - 1 := by omega
          have h2a : 2 * ((p + 1) / 2) = p + 1 := by omega
          have hsq : ((p + 1) / 2) * ((p + 1) / 2) ≤ ((p + 1) / 2) * (p - 1) :=
            Nat.mul_le_mul_left _ ha_le
          have hexp : 2 * (((p + 1) / 2) * (p - 1)) = (p + 1) * (p - 1) := by
            rw [← Nat.mul_assoc, h2a]
          have hdiff : (p + 1) * (p - 1) + 1 = p * p := by
            rw [Nat.add_mul, Nat.one_mul, Nat.mul_sub_left_distrib, Nat.mul_one]
            have hp_le : p ≤ p * p := Nat.le_mul_of_pos_right p (by omega)
            omega
          omega
        change 2 * ((p + 1) / 2) ^ 2 + 1 ≤ p ^ 2
        have hsqa : ((p + 1) / 2) ^ 2 = ((p + 1) / 2) * ((p + 1) / 2) := Nat.pow_two _
        have hsqp : p ^ 2 = p * p := Nat.pow_two p
        rw [hsqa, hsqp]
        exact hstep
      | succ n =>
        have hk2 : 2 ≤ n + 2 := by omega
        have ih' := ih hk2
        have ha_pos : (p + 1) / 2 ≥ 2 := by omega
        have hstep1 : 2 * (((p + 1) / 2) ^ (n + 3)) = ((p + 1) / 2) * (2 * (((p + 1) / 2) ^ (n + 2))) := by
          rw [Nat.pow_succ, Nat.mul_comm (((p + 1) / 2) ^ (n + 2)) ((p + 1) / 2), Nat.mul_left_comm]
        have hstep2 : ((p + 1) / 2) * (2 * (((p + 1) / 2) ^ (n + 2))) + ((p + 1) / 2)
            ≤ ((p + 1) / 2) * (p ^ (n + 2)) := by
          have hfac : ((p + 1) / 2) * (2 * (((p + 1) / 2) ^ (n + 2))) + ((p + 1) / 2)
              = ((p + 1) / 2) * (2 * (((p + 1) / 2) ^ (n + 2)) + 1) := by
            rw [Nat.mul_add, Nat.mul_one]
          rw [hfac]
          exact Nat.mul_le_mul_left _ ih'
        have hstep3 : ((p + 1) / 2) * (p ^ (n + 2)) + p ^ (n + 2) ≤ p * (p ^ (n + 2)) := by
          have h1 : (p + 1) / 2 + 1 ≤ p := by omega
          have := Nat.mul_le_mul_right (p ^ (n + 2)) h1
          rwa [Nat.add_mul, Nat.one_mul] at this
        have hpow_succ : p ^ (n + 3) = p * p ^ (n + 2) := by rw [Nat.pow_succ, Nat.mul_comm]
        have hpos : p ^ (n + 2) ≥ 1 := Nat.one_le_pow _ _ (by omega)
        rw [hstep1, hpow_succ]
        omega
