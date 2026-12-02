-- Prove2me | solution 1 for PvsNP.padding_dominates_logarithmic_exponent
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-02T18:26:45.28841+00:00
-- url     : https://prove2.me/submissions/1fe55ea0-5af5-4021-8e09-baca22f10b8c

import Mathlib

set_option autoImplicit false

namespace Submission

/-- A fixed polynomial padding degree suffices to absorb a fixed
constant multiplying the logarithmic exponent of the diagonal clock. -/
theorem padding_dominates_logarithmic_exponent (n m c a : ℕ)
    (padding : (n + 2)^a ≤ m + 2) (largeDegree : 2*c ≤ a*a) :
    (n + 2)^(c*(n + 2).log2 + c) ≤ (m + 2)^(m + 2).log2 := by
  have basePositive : 0 < n + 2 := by omega
  have longLog : 1 ≤ (n + 2).log2 :=
    (Nat.le_log2 (by omega : n + 2 ≠ 0)).mpr (by omega)
  have floorBound : 2^(n + 2).log2 ≤ n + 2 :=
    (Nat.le_log2 (by omega : n + 2 ≠ 0)).mp le_rfl
  have powBound : 2^(a*(n + 2).log2) ≤ m + 2 := by
    rw [Nat.mul_comm a, pow_mul]
    exact (Nat.pow_le_pow_left floorBound a).trans padding
  have logBound : a*(n + 2).log2 ≤ (m + 2).log2 :=
    (Nat.le_log2 (by omega : m + 2 ≠ 0)).mpr powBound
  have exponent : c*(n + 2).log2 + c ≤ a*(a*(n + 2).log2) := by
    calc
      _ ≤ c*(n + 2).log2 + c*(n + 2).log2 :=
        Nat.add_le_add_left (by simpa using Nat.mul_le_mul_left c longLog) _
      _ = (2*c)*(n + 2).log2 := by ring
      _ ≤ (a*a)*(n + 2).log2 := Nat.mul_le_mul_right _ largeDegree
      _ = _ := Nat.mul_assoc _ _ _
  calc
    _ ≤ (n + 2)^(a*(a*(n + 2).log2)) :=
      Nat.pow_le_pow_right basePositive exponent
    _ = ((n + 2)^a)^(a*(n + 2).log2) := pow_mul _ _ _
    _ ≤ (m + 2)^(a*(n + 2).log2) := Nat.pow_le_pow_left padding _
    _ ≤ _ := Nat.pow_le_pow_right (by omega) logBound

end Submission

theorem solution (n m c a : ℕ)
    (padding : (n + 2)^a ≤ m + 2) (largeDegree : 2*c ≤ a*a) :
    (n + 2)^(c*(n + 2).log2 + c) ≤ (m + 2)^(m + 2).log2 := by
  exact Submission.padding_dominates_logarithmic_exponent n m c a padding largeDegree

#print axioms solution
