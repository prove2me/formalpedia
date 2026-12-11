-- Prove2me | solution 1 for RechtReComplete45.classification_m_le_5_unique_failure
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T21:02:44.792824+00:00
-- url     : https://prove2.me/submissions/bd7cdd44-f6d4-4608-ad7a-acd60a1508eb

import Definitions.hex_c9.hex_52.Def_RechtReComplete45_9EP97Z

open RechtReComplete45
theorem solution (m n : Nat) :
    rechtReHoldsSmall m n = false ↔ (m = 5 ∧ n = 5) := by
  simp [rechtReHoldsSmall]
