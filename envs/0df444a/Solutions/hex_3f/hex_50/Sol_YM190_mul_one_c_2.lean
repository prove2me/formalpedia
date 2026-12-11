-- Prove2me | solution 2 for YM190.mul_one_c
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T08:53:49.779467+00:00
-- url     : https://prove2.me/submissions/160f3963-1623-4bef-b7a9-0d51efacd60e

import Mathlib

theorem solution (a : Nat) : a * 1 = a := Nat.mul_one a
