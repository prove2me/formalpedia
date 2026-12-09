-- Prove2me | solution 2 for IntegralResistanceCore.balanced_bipartite_K_factor
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T09:14:56.735467+00:00
-- url     : https://prove2.me/submissions/6334ad11-5dc1-4a40-928a-2822b3814d82

import Definitions.hex_b7.hex_c8.Def_IntegralResistanceMatrixCore_8ECBJF

open IntegralResistanceCore

theorem solution (a : Nat) (ha : 1 ≤ a) :
    (2 * a - 1) * (2 * a - 1) = 4 * ((a - 1) * (a - 1)) + (4 * a - 3) := by
  rcases a with _ | a'; · omega
  have h1 : 2 * (a' + 1) - 1 = 2 * a' + 1 := by omega
  have h2 : a' + 1 - 1 = a' := by omega
  have h3 : 4 * (a' + 1) - 3 = 4 * a' + 1 := by omega
  rw [h1, h2, h3]
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
  have h4 : (2 * a') * (2 * a') = 4 * (a' * a') := by
    calc
      (2 * a') * (2 * a') = 2 * (a' * (2 * a')) := Nat.mul_assoc 2 a' (2 * a')
      _ = 2 * ((2 * a') * a') := by rw [Nat.mul_comm a' (2 * a')]
      _ = 2 * (2 * (a' * a')) := by rw [Nat.mul_assoc 2 a' a']
      _ = (2 * 2) * (a' * a') := (Nat.mul_assoc 2 2 (a' * a')).symm
  omega
