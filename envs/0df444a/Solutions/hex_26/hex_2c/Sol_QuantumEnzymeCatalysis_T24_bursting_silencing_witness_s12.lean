-- Prove2me | solution 1 for QuantumEnzymeCatalysis.T24_bursting_silencing_witness_s12
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T11:01:25.721736+00:00
-- url     : https://prove2.me/submissions/27851e4b-b248-4e0e-8c33-32d2767a6f6f

import Mathlib

theorem solution :
    (21313 > 21025) ∧ (12 * (4 * 4) + 2 * (4 + 2 + 4) = 212) ∧ (4 * 12 * 212 = 10176) := by norm_num
