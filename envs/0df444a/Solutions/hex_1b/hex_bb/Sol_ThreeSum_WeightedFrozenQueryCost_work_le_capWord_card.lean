-- Prove2me | solution 1 for ThreeSum.WeightedFrozenQueryCost.work_le_capWord_card
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T07:24:57.36907+00:00
-- url     : https://prove2.me/submissions/2744bb56-48cb-4202-b454-52c54135291e

import Definitions.hex_e6.hex_f6.Def_Submission_Weighted_Cache
import Definitions.hex_24.hex_fe.Def_Submission_Weighted_NearEnumeration
import Definitions.hex_ef.hex_d1.Def_Submission_Weighted_NearBankEnumeration
import Definitions.hex_61.hex_2c.Def_Submission_ThreeSum_TernaryBank
import Definitions.hex_a7.hex_9f.Def_Submission_ThreeSum_TernaryFrozenQueryCost
import Definitions.hex_8c.hex_24.Def_Submission_Weighted_FrozenQueryCost
import Theorems.hex_4c.hex_0f.Thm_ThreeSum_WeightedFrozenQueryCost_work_le_enumerated_queries
import Theorems.hex_4e.hex_c3.Thm_ThreeSum_WeightedFrozenQueryCost_wordList_capWord
import Theorems.hex_1e.hex_1f.Thm_ThreeSum_TernaryFrozenQueryCost_wordList_capWord
import Theorems.hex_4f.hex_b7.Thm_ThreeSum_TernaryNearBankEnumeration_codes_length_eq_nearWords_card
import Theorems.hex_91.hex_88.Thm_ThreeSum_WeightedNearBankEnumeration_codes_length_eq_nearWords_card


set_option autoImplicit false
open ThreeSum ThreeSum.WeightedFrozenQueryCost
open Finset WeightedCache WeightedEnumeration
namespace ThreeSum.WeightedFrozenQueryCost
theorem _root_.solution {N : ℕ} (T : ℕ) (coords : List (Fin N))
    (hcoords : coords.Nodup) (R : Word N) :
    work T coords R≤(coords.length+1)*
      (WeightedNearBankEnumeration.nearWords (capWord coords R) (cacheCost R+1024-T)).card := by
  have hh := work_le_enumerated_queries T coords hcoords R
  rw [←wordList_capWord coords R,
    WeightedNearBankEnumeration.codes_length_eq_nearWords_card] at hh
  exact hh
end ThreeSum.WeightedFrozenQueryCost
