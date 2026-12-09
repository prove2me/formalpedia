-- Prove2me | solution 1 for Prove2MeUpperLowerLurothInterval.Ioc_subset_setSum_of_closure
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T10:57:01.996803+00:00
-- url     : https://prove2.me/submissions/1ebb5ac0-e3ff-4866-bbe9-07101aac7b2f
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_38.hex_21.Def_Prove2MeUpperLowerLurothInterval
import Definitions.hex_c3.hex_43.Def_Prove2MeUpperLowerLurothInterval_Prefix
import Theorems.hex_f5.hex_9d.Thm_Prove2MeUpperLowerLurothInterval_upperDigitSet_isCompact
import Theorems.hex_0c.hex_f7.Thm_Prove2MeUpperLowerLurothInterval_closure_lowerDigitSet_isCompact
import Theorems.hex_c6.hex_67.Thm_Prove2MeUpperLowerLurothInterval_closure_lowerDigitSet_mem_or_prefix
import Theorems.hex_dd.hex_89.Thm_Prove2MeUpperLowerLurothInterval_prefix_endpoint_left_isolated
import Theorems.hex_7f.hex_c7.Thm_Prove2MeUpperLowerLurothInterval_Ioc_subset_setSum_of_isolated_endpoints

open Prove2MeUpperLowerLurothInterval

theorem solution (k : ℕ) (hk : 3 ≤ k)
    (hclos : setSum (upperDigitSet k) (closure (lowerDigitSet k)) = Set.Icc (diameter k) (1 + diameter k)) :
    Set.Ioc (diameter k) (1 + diameter k) ⊆ setSum (upperDigitSet k) (lowerDigitSet k) := by
  have hk2 : 2 ≤ k := by omega
  refine Ioc_subset_setSum_of_isolated_endpoints k hk
    (upperDigitSet_isCompact k hk2)
    (closure_lowerDigitSet_isCompact k hk2)
    hclos ?_
  intro e heS heB
  rcases closure_lowerDigitSet_mem_or_prefix k hk e heS with heB' | ⟨w, hw, rfl⟩
  · exact absurd heB' heB
  · exact prefix_endpoint_left_isolated k hk w hw
