-- Prove2me | Definitions.hex_94.hex_b2.Def_WSubmissionThreeSumTernaryBankEnumeration
-- name    : WSubmissionThreeSumTernaryBankEnumeration
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T20:20:33.897347+00:00
-- url     : https://prove2.me/theorems/94b2774f-b8c8-5842-97cb-f9b97d3dafdb
-- title:
--   W module Submission.ThreeSum.TernaryBankEnumeration
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_c5.hex_c8.Def_WSubmissionThreeSumTernaryAddresses
import Definitions.hex_51.hex_53.Def_WSubmissionThreeSumTernaryBank
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-!
# Exact connection between the computable enumerator and the rank bank
-/

namespace ThreeSum.TernaryBankEnumeration

open ThreeSum.TernaryEnumeration ThreeSum.TernaryAddresses
open ThreeSum.TernaryJointType ThreeSum.TernaryBank

def wordList {N : ℕ} (w : TritWord N) : List ℕ := List.ofFn (fun i => (w i).val)

@[simp] theorem wordList_length {N : ℕ} (w : TritWord N) : (wordList w).length = N := by
  simp [wordList]

@[simp] theorem wordList_sum {N : ℕ} (w : TritWord N) : (wordList w).sum = rank w := by
  simp [wordList, rank, List.sum_ofFn]

theorem wordList_digits {N : ℕ} (w : TritWord N) : ∀ d ∈ wordList w, d < 3 := by
  intro d hd
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hd
  exact (w i).isLt

theorem wordList_injective (N : ℕ) : Function.Injective (@wordList N) := by
  intro w v h
  funext i
  apply Fin.ext
  have hh := congrArg (fun l : List ℕ => l[i.val]?) h
  simpa [wordList, i.isLt] using hh

theorem wordList_mem_words {N T : ℕ} (w : TritWord N) :
    wordList w ∈ words N T ↔ w ∈ bank N T := by
  rw [mem_words, mem_bank]
  simp only [wordList_length, wordList_sum, true_and]
  exact and_iff_right (wordList_digits w)

def fromList {N : ℕ} (xs : List ℕ) (hlen : xs.length = N)
    (hdigits : ∀ d ∈ xs, d < 3) : TritWord N := fun i =>
  ⟨xs[i.val]'(by omega), hdigits _ (List.getElem_mem (by omega))⟩

theorem wordList_fromList {N : ℕ} (xs : List ℕ) (hlen : xs.length = N)
    (hdigits : ∀ d ∈ xs, d < 3) : wordList (fromList xs hlen hdigits) = xs := by
  apply List.ext_getElem
  · simp [wordList, hlen]
  · intro i hi hj
    simp only [wordList, List.getElem_ofFn, fromList]

theorem words_image_bank (N T : ℕ) :
    (words N T).toFinset = (bank N T).image wordList := by
  ext xs
  constructor
  · intro hx
    have hx' := List.mem_toFinset.mp hx
    obtain ⟨hlen, hdigits, hsum⟩ := (mem_words N T xs).mp hx'
    let w := fromList xs hlen hdigits
    have hlist : wordList w = xs := wordList_fromList xs hlen hdigits
    apply Finset.mem_image.mpr
    refine ⟨w, ?_, hlist⟩
    apply (wordList_mem_words w).mp
    simpa only [hlist] using hx'
  · intro hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
    exact List.mem_toFinset.mpr ((wordList_mem_words w).mpr hw)

theorem words_nodup (N T : ℕ) : (words N T).Nodup := by
  have hc := codes_nodup N T
  rw [codes_eq_map] at hc
  exact List.Nodup.of_map code hc

theorem codes_length_eq_bank_card (N T : ℕ) :
    (codes N T).length = (bank N T).card := by
  rw [codes_length, ← List.toFinset_card_of_nodup (words_nodup N T), words_image_bank]
  exact Finset.card_image_of_injective _ (wordList_injective N)

theorem codes_length_gibbs (N T : ℕ) (y : ℝ) (hy : 0 ≤ y) (hy1 : y ≤ 1) :
    (codes N T).length * y ^ T ≤ (1 + y + y ^ 2) ^ N := by
  rw [codes_length_eq_bank_card]
  exact bank_card_gibbs N T y hy hy1

end ThreeSum.TernaryBankEnumeration
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


