-- Prove2me | solution 1 for BalanceSpecification.MarkerExtension.exists_last_marker_split
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T02:26:55.281459+00:00
-- url     : https://prove2.me/submissions/f3478353-07fe-4050-89c2-f8d58cdd7051

module
public import Definitions.hex_e1.hex_36.Def_BalanceSpecificaton_MarkerExtension
public import Mathlib.Tactic
public import Definitions.hex_b8.hex_61.Def_BalanceSpecificaton_MarkerRight
public import Theorems.hex_58.hex_7d.Thm_BalanceSpecification_MarkerEmbedding_block_mapConfiguration
public import Theorems.hex_a9.hex_32.Thm_BalanceSpecification_follower_card_reverseLanguage
public import Theorems.hex_a9.hex_e7.Thm_BalanceSpecification_getElem_block
public import Theorems.hex_12.hex_ea.Thm_BalanceSpecification_length_block
public import Theorems.hex_72.hex_b9.Thm_BalanceSpecification_mem_allWords
public import Theorems.hex_a6.hex_a9.Thm_BalanceSpecification_mem_followerFinset
public import Theorems.hex_3d.hex_b3.Thm_BalanceSpecification_mem_forbiddenShift_iff
public import Theorems.hex_4c.hex_9b.Thm_BalanceSpecification_mem_predecessorFinset
public import Theorems.hex_e7.hex_1d.Thm_BalanceSpecification_mem_shortWords
public import Theorems.hex_81.hex_58.Thm_BalanceSpecification_mem_wordFinset
public import Theorems.hex_6e.hex_a6.Thm_BalanceSpecification_nil_mem_generatedWords
public import Theorems.hex_cd.hex_e3.Thm_BalanceSpecification_periodicConfiguration_shift
public import Theorems.hex_a0.hex_9b.Thm_BalanceSpecification_wordCount_reverseLanguage
attribute [local simp] BalanceSpecification.MarkerEmbedding.block_mapConfiguration
attribute [local simp] BalanceSpecification.follower_card_reverseLanguage
attribute [local simp] BalanceSpecification.getElem_block
attribute [local simp] BalanceSpecification.length_block
attribute [local simp] BalanceSpecification.mem_allWords
attribute [local simp] BalanceSpecification.mem_followerFinset
attribute [local simp] BalanceSpecification.mem_forbiddenShift_iff
attribute [local simp] BalanceSpecification.mem_predecessorFinset
attribute [local simp] BalanceSpecification.mem_shortWords
attribute [local simp] BalanceSpecification.mem_wordFinset
attribute [local simp] BalanceSpecification.nil_mem_generatedWords
attribute [local simp] BalanceSpecification.periodicConfiguration_shift
attribute [local simp] BalanceSpecification.wordCount_reverseLanguage



set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open BalanceSpecification BalanceSpecification.MarkerExtension
variable {A : Type*}
namespace BalanceSpecification.MarkerExtension
theorem _root_.solution {u : Word (Option A)} (hu : none ∈ u) :
    ∃ p q : Word (Option A), u = p ++ none :: q ∧ none ∉ q := by
  induction u with
  | nil => simp only [List.not_mem_nil] at hu
  | cons a u ih =>
    by_cases htail : none ∈ u
    · obtain ⟨p, q, hsplit, hq⟩ := ih htail
      exact ⟨a :: p, q, by simp only [List.cons_append, hsplit], hq⟩
    · have ha : a = none := by
        simpa only [List.mem_cons, htail, or_false, eq_comm] using hu
      subst a
      exact ⟨[], u, rfl, htail⟩
end BalanceSpecification.MarkerExtension
