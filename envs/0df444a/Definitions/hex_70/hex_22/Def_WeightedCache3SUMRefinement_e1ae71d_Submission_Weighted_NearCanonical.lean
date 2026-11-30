-- Prove2me | Definitions.hex_70.hex_22.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_NearCanonical
-- name    : WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_NearCanonical
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-04T10:42:20.421192+00:00
-- url     : https://prove2.me/theorems/70220a34-3acf-4952-8208-666d74557a21
-- title:
--   NearCanonical
-- statement:
--   Definitions and structural lemmas for NearCanonical, from the weighted-cache deterministic 3SUM development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/e1ae71db2231f172c6541820e2ce0a54aa14fc64/Submission/Weighted/NearCanonical.lean

import Definitions.hex_a2.hex_83.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_NearBankEnumeration
import Definitions.hex_d6.hex_a0.Def_Submission_ThreeSum_TernaryCodeSemantics
import Definitions.hex_46.hex_48.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_NearPair
import Theorems.hex_f6.hex_ef.Thm_ThreeSum_TernaryBankEnumeration_wordList_digits
import Theorems.hex_a5.hex_07.Thm_ThreeSum_TernaryBankEnumeration_wordList_length
import Theorems.hex_df.hex_f7.Thm_ThreeSum_TernaryEnumeration_mem_words
import Theorems.hex_1a.hex_3c.Thm_ThreeSum_TernaryNearEnumeration_admitted_digits
import Theorems.hex_a5.hex_09.Thm_ThreeSum_TernaryNearEnumeration_admitted_length
import Theorems.hex_e8.hex_07.Thm_ThreeSum_TernaryNearEnumeration_mem_words
import Theorems.hex_fa.hex_0a.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedBankEnumeration_wordList_digits
import Theorems.hex_9b.hex_c8.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedBankEnumeration_wordList_length
import Theorems.hex_a8.hex_66.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedEnumeration_mem_words
import Theorems.hex_a8.hex_b1.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedNearEnumeration_admitted_digits
import Theorems.hex_68.hex_36.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedNearEnumeration_admitted_length
import Theorems.hex_1b.hex_c2.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedNearEnumeration_mem_words
attribute [local simp] ThreeSum.TernaryBankEnumeration.wordList_length
attribute [local simp] WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedBankEnumeration.wordList_length


set_option autoImplicit false
namespace WeightedCache3SUMRefinement_e1ae71d
open _root_.ThreeSum
namespace ThreeSum.WeightedNearCanonical
open ThreeSum.TernaryJointType ThreeSum.WeightedNearBankEnumeration ThreeSum.WeightedBankEnumeration
open ThreeSum.TernaryBank (Below)
open ThreeSum.TernaryCodeSemantics
set_option maxHeartbeats 2000000
def word {N : ℕ} (Q : TritWord N) (D j : ℕ) : TritWord N :=
  if hj : j<(WeightedNearEnumeration.words (wordList Q) D).length then
    fromList (WeightedNearEnumeration.words (wordList Q) D)[j]
      ((WeightedNearEnumeration.admitted_length
        ((WeightedNearEnumeration.mem_words _ _ _).mp (List.getElem_mem hj))).trans (wordList_length Q))
      (WeightedNearEnumeration.admitted_digits (wordList_digits Q)
        ((WeightedNearEnumeration.mem_words _ _ _).mp (List.getElem_mem hj)))
  else fun _ => 0
end ThreeSum.WeightedNearCanonical
end WeightedCache3SUMRefinement_e1ae71d


