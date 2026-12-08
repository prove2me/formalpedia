-- Prove2me | solution 1 for F129LineJoinMultipartiteCore.gcd_lcm_product
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-08T20:29:25.031389+00:00
-- url     : https://prove2.me/submissions/99621f6b-02d8-4823-81a4-43a00892419e

import Mathlib.Data.Nat.GCD.Basic

theorem solution (a b : Nat) : Nat.gcd a b * Nat.lcm a b = a * b :=
  Nat.gcd_mul_lcm a b
