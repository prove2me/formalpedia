-- Prove2me | solution 1 for CommutatorMagic.d4_crystal_unitary_orthogonal_interlacing
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T10:41:15.791829+00:00
-- url     : https://prove2.me/submissions/723daeeb-c2e9-455b-80c2-df870a19292b

import Mathlib.Tactic

theorem solution :
    (1 : Int) * 1 - 12 * 1 + 1 = -10 ∧
    5 * (1 * 1) - 48 * 1 + 3 = -40 ∧
    5 * (1 * 1) - 40 * 1 + 2 = -33 ∧
    (8 : Int) * 5 < 48 ∧ (48 : Int) < 12 * 5 := by norm_num
