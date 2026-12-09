-- Prove2me | solution 1 for F136SymmetricDesignLeviCore.levi_handshake
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T01:13:53.718641+00:00
-- url     : https://prove2.me/submissions/5ed25e28-a0c9-4bed-b4c3-6cf61ea53bec

theorem solution (v k : Nat) :
    2 * (v * k) = (2 * v) * k := by
  rw [← Nat.mul_assoc]
