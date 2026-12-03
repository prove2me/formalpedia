-- Prove2me | solution 1 for LaverTable.FiniteTable.q5_exists
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-03T03:09:47.529954+00:00
-- url     : https://prove2.me/submissions/eeb7e092-8bac-4a53-a8f3-e88c865f9da0
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_16.hex_57.Def_LaverTable_Period
import Theorems.hex_94.hex_95.Thm_LaverTable_FiniteTable_first_row_period_unbounded
import Theorems.hex_db.hex_ac.Thm_LaverTable_FiniteTable_q5_from_threshold
import Theorems.hex_02.hex_f1.Thm_LaverTable_FiniteTable_exists_finite_table

set_option autoImplicit false

open LaverTable.FiniteTable

theorem solution :
    ∃ (family : BinaryFamily), ∃ m : Nat, Q5At family m := by
  classical
  let family : BinaryFamily := fun n => Classical.choice (exists_finite_table n)
  obtain ⟨m, hm⟩ := first_row_period_unbounded family 5
  have h32 : PeriodAtLeast32 (family m) := by
    intro p hp
    have h := hm p hp
    norm_num at h ⊢
    exact h
  obtain ⟨k, hk, hQ⟩ := q5_from_threshold family m h32
  exact ⟨family, k, hQ⟩
