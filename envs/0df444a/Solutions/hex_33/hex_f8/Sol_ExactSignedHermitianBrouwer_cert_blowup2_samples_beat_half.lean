-- Prove2me | solution 1 for ExactSignedHermitianBrouwer.cert_blowup2_samples_beat_half
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T10:08:21.479597+00:00
-- url     : https://prove2.me/submissions/2ef4b4c5-24a9-4737-b223-12edb3eb5070

import Mathlib

theorem solution :
    (2 * (3 ^ 3 + 1) = 56 ∧ 3 ^ 2 - 3 + 1 = 7 ∧ 56 - 7 = 49 ∧ 3 * 3 * 2 * 7 = 2 * 63) ∧
    (2 * (5 ^ 3 + 1) = 252 ∧ 5 ^ 2 - 5 + 1 = 21 ∧ 252 - 21 = 231 ∧ 3 * 5 * 4 * 21 = 2 * 630) ∧
    (2 * (7 ^ 3 + 1) = 688 ∧ 7 ^ 2 - 7 + 1 = 43 ∧ 688 - 43 = 645 ∧ 3 * 7 * 6 * 43 = 2 * 2709) ∧
    (2 * (11 ^ 3 + 1) = 2664 ∧ 11 ^ 2 - 11 + 1 = 111 ∧ 2664 - 111 = 2553 ∧ 3 * 11 * 10 * 111 = 2 * 18315) ∧
    ((18315 : Nat) ^ 3 * 8 > 2553 ^ 4) := by norm_num
