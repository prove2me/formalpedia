-- Prove2me | solution 1 for F136SymmetricDesignLeviCore.levi_at_k_dim
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T01:13:36.899804+00:00
-- url     : https://prove2.me/submissions/07361b5f-7144-4533-8ef2-f2de6fb5f31d

theorem solution (v : Nat) (hv : 1 <= v) :
    (2 * v - 2) + 1 + 1 = 2 * v := by omega
