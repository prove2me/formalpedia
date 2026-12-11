-- Prove2me | solution 1 for ExactSignedHermitianBrouwer.cert_conference_strictly_suboptimal
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T10:07:48.497979+00:00
-- url     : https://prove2.me/submissions/ff19322f-9b71-4826-8295-e23aa0d3f994

import Mathlib

theorem solution :
    ((3 : Nat) ^ 3 * 128 < 27 * 8 ^ 3) ∧
    ((3 : Nat) * 8 = 24) ∧
    ((1 : Nat) < 2) := by norm_num
