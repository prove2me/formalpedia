-- Prove2me | solution 1 for ThreeSum.WeightedBankEnumeration.codes_length_eq_bank_card
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T07:14:50.5165+00:00
-- url     : https://prove2.me/submissions/7f78c8a1-d670-4786-85f8-a4ddafc26b6c

import Definitions.hex_fd.hex_96.Def_Submission_Weighted_Addresses
import Definitions.hex_e6.hex_f6.Def_Submission_Weighted_Cache
import Definitions.hex_61.hex_2c.Def_Submission_ThreeSum_TernaryBank
import Definitions.hex_06.hex_dc.Def_Submission_Weighted_BankEnumeration
import Theorems.hex_2f.hex_80.Thm_ThreeSum_WeightedBankEnumeration_wordList_injective
import Theorems.hex_ea.hex_45.Thm_ThreeSum_WeightedBankEnumeration_words_image_bank
import Theorems.hex_b2.hex_6a.Thm_ThreeSum_WeightedBankEnumeration_words_nodup
import Theorems.hex_73.hex_bd.Thm_ThreeSum_TernaryAddresses_codes_length
import Theorems.hex_63.hex_8d.Thm_ThreeSum_WeightedAddresses_codes_length
attribute [local simp] ThreeSum.TernaryAddresses.codes_length
attribute [local simp] ThreeSum.WeightedAddresses.codes_length



set_option autoImplicit false
open ThreeSum ThreeSum.WeightedBankEnumeration
open ThreeSum.WeightedEnumeration ThreeSum.WeightedAddresses
open ThreeSum.TernaryJointType
namespace ThreeSum.WeightedBankEnumeration
theorem _root_.solution (N T : ℕ) :
    (codes N T).length = (bank N T).card := by
  rw [codes_length, ← List.toFinset_card_of_nodup (words_nodup N T), words_image_bank]
  exact Finset.card_image_of_injective _ (wordList_injective N)
end ThreeSum.WeightedBankEnumeration
