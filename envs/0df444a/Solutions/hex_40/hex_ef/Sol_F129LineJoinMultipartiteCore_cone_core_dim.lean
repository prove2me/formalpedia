-- Prove2me | solution 1 for F129LineJoinMultipartiteCore.cone_core_dim
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-08T20:28:58.666489+00:00
-- url     : https://prove2.me/submissions/e90a6d78-c74d-4340-af9a-6a0aed4aa9b8

theorem solution (n r : Nat) (hr : 2 <= r) :
    (r - 2) + (n + 2) = n + r := by
  omega
