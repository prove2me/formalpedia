-- Prove2me | solution 1 for QuantumLaplacianEnergy.thm2_stationary_3_5_radical_collapse
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:56:06.50878+00:00
-- url     : https://prove2.me/submissions/72d4fdc0-254c-4929-9df6-67cfea5e9a27

import Definitions.hex_d5.hex_06.Def_QuantumLaplacianEnergyCore_8DDSZ5

open QuantumLaplacianEnergy QuantumLaplacianEnergy.ZGauss

theorem solution (k x : Int) (hx : 4 * x = 3 * (k * k) + 5 * k) :
    (k * k + 4 * x = 4 * (k * k) + 5 * k) ∧
    (4 * (k * k) * (k - 1) + 4 * (2 * (k * k) - x) = (k - 1) * (4 * (k * k) + 5 * k)) := by
  have h1 : k * k + 4 * x = 4 * (k * k) + 5 * k := by omega
  have h2 : 4 * (k * k) * (k - 1) + 4 * (2 * (k * k) - x) = (k - 1) * (4 * (k * k) + 5 * k) := by
    have ha : 4 * (2 * (k * k) - x) = 8 * (k * k) - 4 * x := by omega
    rw [ha, hx, Int.mul_sub, Int.mul_one, Int.sub_mul, Int.one_mul, Int.mul_add]
    have t1 : 4 * (k * k) * k = 4 * (k * k * k) := by rw [Int.mul_assoc]
    have t2 : k * (4 * (k * k)) = 4 * (k * k * k) := by
      rw [Int.mul_left_comm, Int.mul_assoc]
    have t3 : k * (5 * k) = 5 * (k * k) := by rw [Int.mul_left_comm]
    rw [t1, t2, t3]; omega
  exact ⟨h1, h2⟩
