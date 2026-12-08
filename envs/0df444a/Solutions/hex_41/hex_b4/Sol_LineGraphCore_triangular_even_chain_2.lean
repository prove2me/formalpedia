-- Prove2me | solution 1 for LineGraphCore.triangular_even_chain_2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T19:46:22.768949+00:00
-- url     : https://prove2.me/submissions/e68648cf-1dd0-4104-9370-62d678664c39

theorem solution (k : Nat) (hk : 3 ≤ k) :
    2 * (2 * k - 4) ∣ (2 * k - 2) * (2 * k - 4) := by
  refine ⟨k - 1, ?_⟩
  have h1 : 2 * k - 2 = (k - 1) * 2 := by omega
  rw [h1, Nat.mul_comm (k - 1) 2, Nat.mul_assoc 2 (k - 1) (2 * k - 4),
      Nat.mul_comm (k - 1) (2 * k - 4), ← Nat.mul_assoc]
