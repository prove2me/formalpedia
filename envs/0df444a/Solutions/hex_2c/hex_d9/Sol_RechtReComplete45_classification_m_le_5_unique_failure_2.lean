-- Prove2me | solution 2 for RechtReComplete45.classification_m_le_5_unique_failure
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:32:54.870879+00:00
-- url     : https://prove2.me/submissions/3f4fcc26-fc29-45b3-8493-3cc10f7b5607

import Definitions.hex_c9.hex_52.Def_RechtReComplete45_9EP97Z

open RechtReComplete45

theorem solution (m n : Nat) :
    rechtReHoldsSmall m n = false ↔ (m = 5 ∧ n = 5) := by
  unfold rechtReHoldsSmall
  grind
