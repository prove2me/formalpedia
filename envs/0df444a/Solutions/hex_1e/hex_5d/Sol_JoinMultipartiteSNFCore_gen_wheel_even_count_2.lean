-- Prove2me | solution 2 for JoinMultipartiteSNFCore.gen_wheel_even_count
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:17:07.75777+00:00
-- url     : https://prove2.me/submissions/e9888f8f-4577-4e7d-b787-191f1b4ea172

theorem solution (a s : Nat) (ha : a ≥ 1) (hs : s ≥ 2) :
    (a + 2 * s - 3) + 1 + 1 + 1 = a + 2 * s := by
  omega
