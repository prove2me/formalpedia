-- Prove2me | solution 1 for Prove2MeUpperLowerLurothInterval.Icc_subset_closure_sum
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T10:29:59.547624+00:00
-- url     : https://prove2.me/submissions/b8746a9d-d59b-4583-b96c-fe109f26dfed
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_38.hex_21.Def_Prove2MeUpperLowerLurothInterval
import Theorems.hex_f5.hex_9d.Thm_Prove2MeUpperLowerLurothInterval_upperDigitSet_isCompact
import Theorems.hex_0c.hex_f7.Thm_Prove2MeUpperLowerLurothInterval_closure_lowerDigitSet_isCompact
import Theorems.hex_58.hex_2a.Thm_Prove2MeUpperLowerLurothInterval_thickness_product_ge_one
import Theorems.hex_d0.hex_6a.Thm_Prove2MeUpperLowerLurothInterval_oriented_gap_sum_of_compact

open Prove2MeUpperLowerLurothInterval

theorem solution (k : ℕ) (hk : 3 ≤ k) :
    Set.Icc (diameter k) (1 + diameter k) ⊆ setSum (upperDigitSet k) (closure (lowerDigitSet k)) := by
  have hk2 : 2 ≤ k := by omega
  exact oriented_gap_sum_of_compact k hk
    (upperDigitSet_isCompact k hk2)
    (closure_lowerDigitSet_isCompact k hk2)
    (thickness_product_ge_one k hk)
