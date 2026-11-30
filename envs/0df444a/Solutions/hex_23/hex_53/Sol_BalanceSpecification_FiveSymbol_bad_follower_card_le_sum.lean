-- Prove2me | solution 1 for BalanceSpecification.FiveSymbol.bad_follower_card_le_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T02:48:29.469857+00:00
-- url     : https://prove2.me/submissions/d189b562-e0dd-4164-b0d7-ef5d183f952b

module
public import Definitions.hex_11.hex_8e.Def_BalanceSpecificaton_FiveSymbol
public import Definitions.hex_19.hex_58.Def_BalanceSpecificaton_CountBounds
public import Mathlib.Tactic
public import Definitions.hex_2e.hex_c0.Def_BalanceSpecificaton_FiveSymbolBalance
public import Theorems.hex_a1.hex_cc.Thm_BalanceSpecification_FiveSymbol_bad_follower_mem_crossing_cover
public import Theorems.hex_da.hex_91.Thm_BalanceSpecification_FiveSymbol_rightCrossingCover_card_le
public import Theorems.hex_a9.hex_32.Thm_BalanceSpecification_follower_card_reverseLanguage
public import Theorems.hex_a9.hex_e7.Thm_BalanceSpecification_getElem_block
public import Theorems.hex_12.hex_ea.Thm_BalanceSpecification_length_block
public import Theorems.hex_72.hex_b9.Thm_BalanceSpecification_mem_allWords
public import Theorems.hex_a6.hex_a9.Thm_BalanceSpecification_mem_followerFinset
public import Theorems.hex_3d.hex_b3.Thm_BalanceSpecification_mem_forbiddenShift_iff
public import Theorems.hex_4c.hex_9b.Thm_BalanceSpecification_mem_predecessorFinset
public import Theorems.hex_81.hex_58.Thm_BalanceSpecification_mem_wordFinset
public import Theorems.hex_a1.hex_19.Thm_BalanceSpecification_shortlexWord_zero
public import Theorems.hex_a0.hex_9b.Thm_BalanceSpecification_wordCount_reverseLanguage
attribute [local simp] BalanceSpecification.follower_card_reverseLanguage
attribute [local simp] BalanceSpecification.getElem_block
attribute [local simp] BalanceSpecification.length_block
attribute [local simp] BalanceSpecification.mem_allWords
attribute [local simp] BalanceSpecification.mem_followerFinset
attribute [local simp] BalanceSpecification.mem_forbiddenShift_iff
attribute [local simp] BalanceSpecification.mem_predecessorFinset
attribute [local simp] BalanceSpecification.mem_wordFinset
attribute [local simp] BalanceSpecification.shortlexWord_zero
attribute [local simp] BalanceSpecification.wordCount_reverseLanguage



set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open BalanceSpecification BalanceSpecification.FiveSymbol
namespace BalanceSpecification.FiveSymbol
theorem _root_.solution {u : Word Alphabet} (hu : u ∈ language shift) (n : ℕ) :
    ((wordFinset (language shift) n) \ followerFinset (language shift) u n).card ≤
      ∑ l ∈ Finset.Icc 1 n, l * wordCount (language shift) (n - l) := by
  classical
  have hsub : (wordFinset (language shift) n) \ followerFinset (language shift) u n ⊆
      (Finset.Icc 1 n).biUnion (rightCrossingCover n) := by
    intro v hv
    obtain ⟨hvW, hnot⟩ := Finset.mem_sdiff.mp hv
    obtain ⟨hvL, hvlen⟩ := mem_wordFinset.mp hvW
    have hbad : u ++ v ∉ language shift := by
      intro huv
      exact hnot (mem_followerFinset.mpr ⟨hvL, hvlen, huv⟩)
    obtain ⟨l, hl, hln, hcov⟩ := bad_follower_mem_crossing_cover hu hvL hbad
    exact Finset.mem_biUnion.mpr ⟨l, Finset.mem_Icc.mpr ⟨hl, by omega⟩,
      by simpa only [hvlen] using hcov⟩
  calc
    _ ≤ ((Finset.Icc 1 n).biUnion (rightCrossingCover n)).card := Finset.card_le_card hsub
    _ ≤ ∑ l ∈ Finset.Icc 1 n, (rightCrossingCover n l).card := Finset.card_biUnion_le
    _ ≤ _ := Finset.sum_le_sum (fun l hl => rightCrossingCover_card_le n
      (Nat.zero_lt_of_lt (Finset.mem_Icc.mp hl).1))
end BalanceSpecification.FiveSymbol
