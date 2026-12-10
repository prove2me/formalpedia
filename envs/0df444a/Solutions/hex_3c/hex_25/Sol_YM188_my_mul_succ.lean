-- Prove2me | solution 1 for YM188.my_mul_succ
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T01:40:37.223802+00:00
-- url     : https://prove2.me/submissions/f168f537-9e3a-4f43-8d79-ecad558385dd

theorem solution (a b : Nat) : a * Nat.succ b = a * b + a := rfl
