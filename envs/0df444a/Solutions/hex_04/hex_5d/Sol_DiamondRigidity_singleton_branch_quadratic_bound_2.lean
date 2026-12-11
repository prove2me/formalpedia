-- Prove2me | solution 2 for DiamondRigidity.singleton_branch_quadratic_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T21:46:02.998858+00:00
-- url     : https://prove2.me/submissions/d5412db2-acf6-4b29-9732-851e992ef6a8

import Definitions.hex_ef.hex_7e.Def_DiamondRigidityCore_9H5T6T

open DiamondRigidity DiamondRigidity.Poset

theorem solution (n r1 : Nat)
    (hr1_lo : 2 ≤ r1) (hr1_hi : r1 + 1 ≤ n) :
    1 + r1 * (n - r1 + 1) ≥ 2 * n - 1 := by
  have hdiff : (r1 - 2) * (n - 1 - r1) ≥ 0 := Nat.zero_le _
  -- Expand: r1 * (n - r1 + 1) - (2n - 2) = (r1 - 2) * (n - 1 - r1) ≥ 0
  -- Proof cleanly by induction on `k := r1 - 2`!
  have hmain : ∀ k m : Nat, 1 + (k + 2) * (m + 2) ≥ 2 * (k + m + 3) - 1 := by
    intro k m
    have hmul : (k + 2) * (m + 2) = k * m + 2 * k + 2 * m + 4 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
      omega
    omega
  have hk := hmain (r1 - 2) (n - 1 - r1)
  have heq1 : r1 - 2 + 2 = r1 := by omega
  have heq2 : n - 1 - r1 + 2 = n - r1 + 1 := by omega
  have heq3 : r1 - 2 + (n - 1 - r1) + 3 = n := by omega
  rw [heq1, heq2, heq3] at hk
  exact hk
