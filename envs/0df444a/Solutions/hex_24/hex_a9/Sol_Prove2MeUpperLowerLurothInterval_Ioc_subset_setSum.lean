-- Prove2me | solution 1 for Prove2MeUpperLowerLurothInterval.Ioc_subset_setSum
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T10:19:58.331752+00:00
-- url     : https://prove2.me/submissions/12a692e9-a893-4492-b576-3646dd0a1297
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_38.hex_21.Def_Prove2MeUpperLowerLurothInterval
import Theorems.hex_7f.hex_15.Thm_Prove2MeUpperLowerLurothInterval_Ioc_subset_setSum_eq_two
import Theorems.hex_d8.hex_8a.Thm_Prove2MeUpperLowerLurothInterval_Ioc_subset_setSum_ge_three

open Prove2MeUpperLowerLurothInterval

theorem solution (k : ℕ) (hk : 2 ≤ k) :
    Set.Ioc (diameter k) (1 + diameter k) ⊆ setSum (upperDigitSet k) (lowerDigitSet k) := by
  by_cases hk2 : k = 2
  · subst hk2
    exact Ioc_subset_setSum_eq_two
  · have hk3 : 3 ≤ k := by omega
    exact Ioc_subset_setSum_ge_three k hk3
