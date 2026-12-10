-- Prove2me | solution 1 for QuantumImmunology.T35_mimicry_pythagorean_witness_5_13
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T04:37:29.040541+00:00
-- url     : https://prove2.me/submissions/7958cab6-bec0-49c9-95e1-47aeed7d8c67

import Mathlib.Tactic.NormNum
theorem solution :
    ((-124 : Int) * 1 + 30 * 5 = 26 * 1) ∧
    (30 * 1 + 20 * 5 = 26 * 5) ∧
    (1 * 1 + 5 * 5 = 26) := by norm_num
