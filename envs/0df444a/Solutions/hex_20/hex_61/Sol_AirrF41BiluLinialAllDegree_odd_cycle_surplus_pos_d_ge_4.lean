-- Prove2me | solution 1 for AirrF41BiluLinialAllDegree.odd_cycle_surplus_pos_d_ge_4
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T04:15:15.067172+00:00
-- url     : https://prove2.me/submissions/c50088f6-f0a7-4295-9c1d-4b7c2f7c039e

import Definitions.hex_dc.hex_a0.Def_BiluLinialAllDegreeCore_9E28MD

open AirrF41BiluLinialAllDegree

theorem solution (d m : Nat) (hd : d ≥ 4) (hm : m ≥ 3) :
    (d - 1) ^ (m + 2) > (d - 3) * (d - 3) ∧ 4 * (d - 3) * (d - 2) > 0 := by
  have hbase : d - 1 ≥ 3 := by omega
  have hstep1 : (d - 1) ^ 2 ≥ (d - 1) * (d - 1) := by
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    exact Nat.le_refl _
  have hlt1 : (d - 3) * (d - 3) < (d - 1) * (d - 1) := by
    exact Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)
  have hpow : (d - 1) ^ 2 ≤ (d - 1) ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hnum1 : d - 3 ≥ 1 := by omega
  have hnum2 : d - 2 ≥ 2 := by omega
  have hnum : 4 * (d - 3) * (d - 2) ≥ 8 := by
    have h4 : 4 * (d - 3) ≥ 4 := by omega
    have := Nat.mul_le_mul h4 hnum2
    omega
  exact ⟨by omega, by omega⟩
