-- Prove2me | solution 1 for SignedGraphDnSNFCore.antibalanced_clique_div
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T21:55:21.358513+00:00
-- url     : https://prove2.me/submissions/5cbc96f1-130a-4a99-bab3-f720cc55bc09

theorem solution (n : Nat) :
    (n - 2) ∣ 2 * (n - 2) * (n - 1) := by
  refine ⟨2 * (n - 1), ?_⟩
  calc 2 * (n - 2) * (n - 1)
      = (n - 2) * 2 * (n - 1) := by rw [Nat.mul_comm 2 (n - 2)]
    _ = (n - 2) * (2 * (n - 1)) := Nat.mul_assoc (n - 2) 2 (n - 1)
