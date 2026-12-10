-- Prove2me | solution 1 for YmPotentialScreening.zero_add_pure
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T04:27:29.053436+00:00
-- url     : https://prove2.me/submissions/e52f0a9f-8a7f-47b8-a1f1-1169b55fc1a2

theorem solution (n : Nat) : 0 + n = n := Nat.zero_add n
