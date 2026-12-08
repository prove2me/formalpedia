-- Prove2me | solution 2 for F129LineJoinMultipartiteCore.gcd_lcm_product
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T20:36:58.748377+00:00
-- url     : https://prove2.me/submissions/8ffd91a4-465a-4037-80c4-2810931e1fad

theorem solution (a b : Nat) : Nat.gcd a b * Nat.lcm a b = a * b :=
  Nat.gcd_mul_lcm a b
