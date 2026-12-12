-- Prove2me | solution 1 for IntervalOrderBalance.left_packing_tangent
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:23:49.999171+00:00
-- url     : https://prove2.me/submissions/5c0e1a51-98b9-4a64-ad2d-dab3c5302876

import Definitions.hex_99.hex_a6.Def_IntervalOrderBalanceCore_9TT8J0
import Theorems.hex_cb.hex_3e.Thm_IntervalOrderBalance_triSlack_full
import Theorems.hex_bc.hex_0d.Thm_IntervalOrderBalance_triSlack_mono

open IntervalOrderBalance

theorem solution (b : Nat → Nat) (a0 N m : Nat)
    (hb : ∀ k < N, b k ≤ a0) :
    2 * m * partialSum b N ≤ 2 * partialMoment b N + m * (m - 1) * a0 := by
  have hstrong : ∀ K ≤ N,
      2 * m * partialSum b K ≤ 2 * partialMoment b K + triSlack m a0 (min K m) := by
    intro K
    induction K with
    | zero => intro _; simp [partialSum, partialMoment, triSlack]
    | succ K ih =>
      intro hKN
      have hprev := ih (Nat.le_of_succ_le hKN)
      simp only [partialSum, partialMoment]
      rw [Nat.mul_add, Nat.mul_add]
      by_cases hKm : K < m
      · have hm1 : min (K + 1) m = K + 1 := Nat.min_eq_left hKm
        have hm2 : min K m = K := Nat.min_eq_left (Nat.le_of_lt hKm)
        rw [hm1]
        rw [hm2] at hprev
        simp only [triSlack]
        have hbK : b K ≤ a0 := hb K hKN
        have hstep : 2 * m * b K ≤ 2 * ((K + 1) * b K) + 2 * (m - 1 - K) * a0 := by
          have hgap : m = (K + 1) + (m - 1 - K) := by omega
          have hmul1 : 2 * m * b K = 2 * ((K + 1) * b K) + 2 * (m - 1 - K) * b K := by
            have h0 : 2 * m * b K = 2 * ((K + 1) + (m - 1 - K)) * b K := by rw [← hgap]
            rw [h0, Nat.mul_add, Nat.add_mul, Nat.mul_assoc]
          have hmul2 : 2 * (m - 1 - K) * b K ≤ 2 * (m - 1 - K) * a0 :=
            Nat.mul_le_mul_left _ hbK
          omega
        omega
      · have hm1 : min (K + 1) m = m := Nat.min_eq_right (by omega)
        have hm2 : min K m = m := Nat.min_eq_right (by omega)
        rw [hm1]
        rw [hm2] at hprev
        have hle : m ≤ K + 1 := by omega
        have hmul : 2 * m * b K ≤ 2 * ((K + 1) * b K) := by
          rw [Nat.mul_assoc]
          exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right (b K) hle)
        omega
  have hN := hstrong N (Nat.le_refl N)
  have hslack := triSlack_mono m a0 (Nat.min_le_right N m)
  rw [triSlack_full] at hslack
  omega
