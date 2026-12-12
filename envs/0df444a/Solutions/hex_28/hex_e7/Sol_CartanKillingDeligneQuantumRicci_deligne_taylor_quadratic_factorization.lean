-- Prove2me | solution 1 for CartanKillingDeligneQuantumRicci.deligne_taylor_quadratic_factorization
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T09:28:14.850211+00:00
-- url     : https://prove2.me/submissions/1ceeadfb-acd0-46fa-8547-b7181d6908de

import Mathlib

theorem solution (hv x : Int) :
    let T := hv - 3
    let a1_3 := 2 * (hv - 6)
    3 * x * x - (2 * a1_3 + 3 - 3 * T) * x - 3 * T
      = (3 * x - T) * (x + 3) := by
  intro T a1_3; simp only [T, a1_3]; ring
