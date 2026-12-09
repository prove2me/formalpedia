-- Prove2me | solution 1 for HammingJohnsonCore.hamming_chain_4
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T05:29:05.26442+00:00
-- url     : https://prove2.me/submissions/b0229129-6751-4296-bfaa-ce8c5ae2338b

theorem solution (d q : Nat) (hd : 2 ≤ d) :
    (d * (q - 1) * q ^ (d - 1) * (q ^ (d - 2) * (d * (q - 1) + 1))) ∣
    (d * (q - 1) * q ^ (d - 1) * (q ^ (d - 1) * (d * (q - 1) + 1))) := by
  apply Nat.mul_dvd_mul_left
  have hpow : q ^ (d - 1) = q ^ (d - 2) * q := by
    have : d - 1 = (d - 2) + 1 := by omega
    rw [this, Nat.pow_succ]
  rw [hpow]
  refine ⟨q, ?_⟩
  rw [Nat.mul_right_comm (q ^ (d - 2)) q (d * (q - 1) + 1)]
