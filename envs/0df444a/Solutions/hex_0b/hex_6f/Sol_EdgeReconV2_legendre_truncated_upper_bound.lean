-- Prove2me | solution 1 for EdgeReconV2.legendre_truncated_upper_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:26:45.463932+00:00
-- url     : https://prove2.me/submissions/298c1c5c-f7c7-46c9-831f-f7bca9df89a5

import Definitions.hex_06.hex_59.Def_EdgeReconV2_96PV85

open EdgeReconV2 EdgeReconV2.Perm

theorem solution (p s R : Nat) (hp : 2 ≤ p) :
    (p - 1) * legendreSum p s R ≤ R := by
  -- Stronger invariant: `(p - 1) * legendreSum p s R + R / p^s ≤ R`!
  have hstr : ∀ k, (p - 1) * legendreSum p k R + R / (p ^ k) ≤ R := by
    intro k
    induction k with
    | zero => simp [legendreSum]
    | succ k ih =>
      simp only [legendreSum, Nat.mul_add]
      have hdiv : p * (R / (p ^ (k + 1))) ≤ R / (p ^ k) := by
        rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, Nat.mul_comm]
        exact Nat.div_mul_le_self (R / (p ^ k)) p
      have hpm : (p - 1) * (R / (p ^ (k + 1))) + R / (p ^ (k + 1)) = p * (R / (p ^ (k + 1))) := by
        have h1 := Nat.add_mul (p - 1) 1 (R / (p ^ (k + 1)))
        rw [Nat.one_mul, show p - 1 + 1 = p by omega] at h1
        exact h1.symm
      omega
  exact Nat.le_trans (Nat.le_add_right _ _) (hstr s)
