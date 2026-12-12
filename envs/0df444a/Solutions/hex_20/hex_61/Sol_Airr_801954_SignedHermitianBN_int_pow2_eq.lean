-- Prove2me | solution 1 for Airr_801954.SignedHermitianBN.int_pow2_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T00:03:22.910613+00:00
-- url     : https://prove2.me/submissions/fe580985-f621-487b-a1f5-ec1b50850ff0

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

theorem solution (x : Int) : x ^ 2 = x * x := by
  ring
