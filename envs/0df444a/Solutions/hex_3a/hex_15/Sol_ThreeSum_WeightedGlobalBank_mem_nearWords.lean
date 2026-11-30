-- Prove2me | solution 1 for ThreeSum.WeightedGlobalBank.mem_nearWords
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T07:19:15.262087+00:00
-- url     : https://prove2.me/submissions/56f4e06e-612f-4156-9eac-0bbb631b4a41

import Definitions.hex_06.hex_dc.Def_Submission_Weighted_BankEnumeration
import Definitions.hex_ef.hex_d1.Def_Submission_Weighted_NearBankEnumeration
import Definitions.hex_8c.hex_24.Def_Submission_Weighted_FrozenQueryCost
import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Theorems.hex_22.hex_f2.Thm_ThreeSum_TernaryBank_mem_nearWords
import Theorems.hex_65.hex_b6.Thm_ThreeSum_WeightedNearBankEnumeration_mem_nearWords
attribute [local simp] ThreeSum.TernaryBank.mem_nearWords
attribute [local simp] ThreeSum.WeightedNearBankEnumeration.mem_nearWords



set_option autoImplicit false
open ThreeSum ThreeSum.WeightedGlobalBank
open TernaryJointType
namespace ThreeSum.WeightedGlobalBank
theorem _root_.solution {N D : ℕ} {R Q : TritWord N} :
    R∈nearWords Q D ↔ Below R Q ∧ deficit Q R≤D := WeightedNearBankEnumeration.mem_nearWords
end ThreeSum.WeightedGlobalBank
