-- Prove2me | solution 1 for QuantumCloningEstimation.cloning_estimation_surplus_and_quadratic_speedup
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T01:18:33.487678+00:00
-- url     : https://prove2.me/submissions/29ab334f-f78f-48ce-a2b9-47e8f939a32d

import Theorems.hex_8b.hex_06.Thm_QuantumCloningEstimation_mul_pos_int

open QuantumCloningEstimation

theorem solution (d N M C : Int)
    (hd : 2 ≤ d) (hC : 1 ≤ C) (hN : C + d + 1 ≤ N) :
    ((M * (N + 1) + N * (d - 1)) - M * (N + 1) = N * (d - 1)) ∧
    (0 < N * (d - 1)) ∧
    (C * (N + d) < (d - 1) * (N * N)) := by
  have hN1 : 1 ≤ N := by omega
  have hpos : 0 < N * (d - 1) := mul_pos_int hN1 (by omega)
  let k : Int := N - (C + d + 1)
  have hk : 0 ≤ k := by omega
  have hdm2 : 0 ≤ (d - 2) * (N * N) :=
    Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega))
  have hk2 : 0 ≤ k * k := Int.mul_nonneg hk hk
  have hCk : 0 ≤ C * k := Int.mul_nonneg (by omega) hk
  have hdk : 0 ≤ (d + 1) * k := Int.mul_nonneg (by omega) hk
  have hdd : 0 < (d + 1) * (d + 1) := mul_pos_int (by omega) (by omega)
  have hgap : (d - 1) * (N * N) - C * (N + d)
      = (d - 2) * (N * N) + k * k + C * k + 2 * ((d + 1) * k) + C + (d + 1) * (d + 1) := by
    dsimp only [k]
    grind
  exact ⟨by omega, hpos, by omega⟩
