-- Prove2me | solution 1 for Prove2MeUpperLowerLurothInterval.closure_sum_eq_Icc
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T10:27:30.860507+00:00
-- url     : https://prove2.me/submissions/7a827576-673f-49a9-9438-65f4e1924f72
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_38.hex_21.Def_Prove2MeUpperLowerLurothInterval
import Theorems.hex_63.hex_a2.Thm_Prove2MeUpperLowerLurothInterval_closure_sum_subset_Icc
import Theorems.hex_32.hex_2c.Thm_Prove2MeUpperLowerLurothInterval_Icc_subset_closure_sum

open Prove2MeUpperLowerLurothInterval

theorem solution (k : ℕ) (hk : 3 ≤ k) :
    setSum (upperDigitSet k) (closure (lowerDigitSet k)) = Set.Icc (diameter k) (1 + diameter k) := by
  exact Set.Subset.antisymm (closure_sum_subset_Icc k hk) (Icc_subset_closure_sum k hk)
