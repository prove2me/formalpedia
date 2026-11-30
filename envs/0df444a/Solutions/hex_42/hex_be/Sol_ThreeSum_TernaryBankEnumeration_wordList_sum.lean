-- Prove2me | solution 1 for ThreeSum.TernaryBankEnumeration.wordList_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T07:06:24.658428+00:00
-- url     : https://prove2.me/submissions/ae96e05c-c7de-4f41-97c6-90e427646ffb

import Definitions.hex_54.hex_dd.Def_Submission_ThreeSum_TernaryAddresses
import Definitions.hex_61.hex_2c.Def_Submission_ThreeSum_TernaryBank
import Definitions.hex_5c.hex_72.Def_Submission_ThreeSum_TernaryBankEnumeration
import Theorems.hex_a5.hex_07.Thm_ThreeSum_TernaryBankEnumeration_wordList_length
import Theorems.hex_73.hex_bd.Thm_ThreeSum_TernaryAddresses_codes_length
import Theorems.hex_5c.hex_d8.Thm_ThreeSum_TernaryBank_mem_bank
import Theorems.hex_ed.hex_ce.Thm_ThreeSum_TernaryBank_mem_lowerWords
import Theorems.hex_22.hex_f2.Thm_ThreeSum_TernaryBank_mem_nearWords
import Theorems.hex_40.hex_b8.Thm_ThreeSum_TernaryEnumeration_mem_digits
attribute [local simp] ThreeSum.TernaryAddresses.codes_length
attribute [local simp] ThreeSum.TernaryBank.mem_bank
attribute [local simp] ThreeSum.TernaryBank.mem_lowerWords
attribute [local simp] ThreeSum.TernaryBank.mem_nearWords
attribute [local simp] ThreeSum.TernaryEnumeration.mem_digits


attribute [local simp] ThreeSum.TernaryBankEnumeration.wordList_length

set_option autoImplicit false
open ThreeSum ThreeSum.TernaryBankEnumeration
open ThreeSum.TernaryEnumeration ThreeSum.TernaryAddresses
open ThreeSum.TernaryJointType ThreeSum.TernaryBank
namespace ThreeSum.TernaryBankEnumeration
theorem _root_.solution {N : ℕ} (w : TritWord N) : (wordList w).sum = rank w := by
  simp [wordList, rank, List.sum_ofFn]
end ThreeSum.TernaryBankEnumeration
