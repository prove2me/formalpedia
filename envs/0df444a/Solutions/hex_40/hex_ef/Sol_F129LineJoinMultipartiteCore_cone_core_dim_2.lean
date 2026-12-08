-- Prove2me | solution 2 for F129LineJoinMultipartiteCore.cone_core_dim
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T20:31:43.022873+00:00
-- url     : https://prove2.me/submissions/215424b6-7ebd-4fbe-ba9f-b8495cbb669b

theorem solution (n r : Nat) (hr : 2 <= r) :
    (r - 2) + (n + 2) = n + r := by omega
