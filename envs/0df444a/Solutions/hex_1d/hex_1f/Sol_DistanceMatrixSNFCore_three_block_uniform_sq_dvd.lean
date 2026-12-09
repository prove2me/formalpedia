-- Prove2me | solution 1 for DistanceMatrixSNFCore.three_block_uniform_sq_dvd
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:50:35.65233+00:00
-- url     : https://prove2.me/submissions/af6e4c04-267a-46ad-9a24-a2f77c86f9b5

theorem solution (a1 a2 a3 c : Nat) :
    c * c ∣ (a1 * (c * c) + a2 * (c * c) + a3 * (c * c)) := by
  exact ⟨a1 + a2 + a3, by
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm (c * c) a1, Nat.mul_comm (c * c) a2, Nat.mul_comm (c * c) a3]⟩
