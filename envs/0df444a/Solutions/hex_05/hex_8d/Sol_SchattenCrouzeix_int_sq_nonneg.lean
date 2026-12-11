-- Prove2me | solution 1 for SchattenCrouzeix.int_sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T12:43:40.947548+00:00
-- url     : https://prove2.me/submissions/a4fcde93-ba10-4999-b178-f600d5379cf7

import Mathlib

theorem solution (x : Int) : 0 ≤ x * x := mul_self_nonneg x
