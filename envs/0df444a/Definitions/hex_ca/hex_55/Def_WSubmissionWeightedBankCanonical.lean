-- Prove2me | Definitions.hex_ca.hex_55.Def_WSubmissionWeightedBankCanonical
-- name    : WSubmissionWeightedBankCanonical
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T08:32:10.673863+00:00
-- url     : https://prove2.me/theorems/ca5578b3-a1b5-53ec-81a1-7e14b45a1754
-- title:
--   W module Submission.Weighted.BankCanonical
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_a4.hex_4a.Def_WSubmissionWeightedBankStageModel
import Definitions.hex_43.hex_a7.Def_WSubmissionWeightedBankEnumeration
import Definitions.hex_e0.hex_b9.Def_WSubmissionThreeSumTernaryCodeSemantics
import Definitions.hex_48.hex_86.Def_WSubmissionThreeSumTernaryJointType
import Definitions.hex_4e.hex_af.Def_WSubmissionWeightedAddresses
import Definitions.hex_da.hex_1a.Def_WSubmissionWeightedEnumeration
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Adapted from c0ldzy17/Joshua Wharton, proof-factory/3sum-bound,
commit 8af82141280754b0c46d3dacb926426265da6f99. Apache-2.0.
Local change: cache digit costs (0,1705524319087108937388754,3413539902549447179746664); ordinary algebraic rank unchanged.
-/

/-! The exact computably enumerated compact bank supplies the complete sorted
physical enumeration used by the assembler; no separate enumeration is assumed. -/
namespace ThreeSum.WeightedBankCanonical
open ThreeSum.TernaryJointType ThreeSum.WeightedEnumeration
open ThreeSum.WeightedAddresses ThreeSum.WeightedBankEnumeration ThreeSum.WeightedBankStageModel
open ThreeSum.TernaryCodeSemantics
set_option maxHeartbeats 2000000

def word (N T j : ℕ) : TritWord N :=
  if hj : j<(words N T).length then
    fromList (words N T)[j] ((mem_words N T _).mp (List.getElem_mem hj)).1
      ((mem_words N T _).mp (List.getElem_mem hj)).2.1
  else fun _ => 0

theorem wordList_word {N T j : ℕ} (hj : j<(words N T).length) :
    wordList (word N T j)=(words N T)[j] := by
  unfold word
  rw [dif_pos hj]
  exact wordList_fromList _ _ _

theorem word_rank {N T j : ℕ} (hj : j<(words N T).length) : cacheCost (word N T j)≤T := by
  have hr := ((mem_words N T _).mp (List.getElem_mem hj)).2.2
  rwa [← wordList_word hj,wordList_cost] at hr

def enumeration (N T : ℕ) : Enumeration N T (codes N T).length where
  word := word N T
  mem := fun j hj => word_rank (by simpa only [codes_length] using hj)
  complete := by
    intro R hR
    have hm : wordList R∈words N T := (wordList_mem_words R).mpr (mem_bank.mpr hR)
    obtain ⟨j,hj,heq⟩ := List.mem_iff_getElem.mp hm
    refine ⟨j,by simpa only [codes_length] using hj,?_⟩
    exact wordList_injective N ((wordList_word hj).trans heq)

theorem address_word {N T j : ℕ} (hj : j<(codes N T).length) :
    address (word N T j)=(codes N T)[j] := by
  have hj' : j<(words N T).length := by simpa only [codes_length] using hj
  rw [address,←WeightedAddresses.code_eq_original]
  change WeightedAddresses.code (wordList (word N T j)) = _
  rw [wordList_word hj']
  simp only [codes_eq_map,List.getElem_map]

theorem sorted (N T : ℕ) : ∀ j k, j<k → k<(codes N T).length →
    address ((enumeration N T).word j)<address ((enumeration N T).word k) := by
  intro j k hj hk
  change address (word N T j)<address (word N T k)
  rw [address_word (by omega),address_word hk]
  exact List.pairwise_iff_getElem.mp (codes_strictly_sorted N T) j k (by omega) hk hj

/-- The actual enumerator's segment is exactly the assembler's physical code
premise, in the same order. -/
theorem read_of_seg {N T a : ℕ} (μ : ℕ→ℤ)
    (hseg : Light.Seg μ a ((codes N T).map (fun c => (c : ℤ)))) :
    ∀ j<(codes N T).length, μ (a+j)=(address ((enumeration N T).word j) : ℤ) := by
  intro j hj
  have hs := hseg j (by simpa using hj)
  simpa [List.bind_eq_flatMap,← List.map_eq_flatMap,enumeration,address_word hj] using hs

end ThreeSum.WeightedBankCanonical
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


