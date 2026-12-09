-- Prove2me | solution 1 for HammingJohnsonCore.hamming_chain_1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T05:28:15.51011+00:00
-- url     : https://prove2.me/submissions/4ad26bbf-b025-4fa3-b064-b6a38b166870

theorem solution (d q : Nat) :
    q ∣ (d * q * (q - 1)) := by
  refine ⟨d * (q - 1), ?_⟩
  rw [Nat.mul_comm d q, Nat.mul_assoc]
