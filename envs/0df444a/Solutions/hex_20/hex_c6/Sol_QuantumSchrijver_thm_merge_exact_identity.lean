-- Prove2me | solution 1 for QuantumSchrijver.thm_merge_exact_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T03:40:43.415394+00:00
-- url     : https://prove2.me/submissions/fff0dc93-2b65-4f8e-9321-5b9d1f4e2d89

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

theorem solution (a b R S : Int) :
    (S - a) * (S - b) * R - S * (S - (a + b)) * R = a * b * R := by
  ring
