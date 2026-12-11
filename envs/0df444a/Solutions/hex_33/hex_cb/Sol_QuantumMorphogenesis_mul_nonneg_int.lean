-- Prove2me | solution 1 for QuantumMorphogenesis.mul_nonneg_int
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T08:17:03.586651+00:00
-- url     : https://prove2.me/submissions/182d362c-86c5-44e8-b19b-fe54593d6972

import Mathlib

theorem solution {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by positivity
