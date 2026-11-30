-- Prove2me | solution 1 for BalanceSpecification.OneSidedExample.Walk.mem_positiveWordCover
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T02:54:17.674415+00:00
-- url     : https://prove2.me/submissions/3c94d88d-dff2-4a77-8c27-9420eedae0a5

module
public import Definitions.hex_b1.hex_26.Def_BalanceSpecificaton_OneSidedGraphLanguage
public import Definitions.hex_19.hex_58.Def_BalanceSpecificaton_CountBounds
public import Definitions.hex_a1.hex_ca.Def_BalanceSpecificaton_Entropy
public import Mathlib.Data.List.Induction
public import Mathlib.Tactic
public import Definitions.hex_08.hex_dc.Def_BalanceSpecificaton_OneSidedBounds
public import Theorems.hex_2c.hex_4c.Thm_BalanceSpecification_OneSidedExample_mem_vertexWords
public import Theorems.hex_6a.hex_bf.Thm_BalanceSpecification_OneSidedExample_Walk_mem_pCover
public import Theorems.hex_04.hex_9f.Thm_BalanceSpecification_OneSidedExample_Walk_mem_qCover
public import Theorems.hex_86.hex_c2.Thm_BalanceSpecification_OneSidedExample_length_runWord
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
attribute [local simp] BalanceSpecification.OneSidedExample.length_runWord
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
open Filter
open scoped Topology
open BalanceSpecification BalanceSpecification.OneSidedExample
namespace BalanceSpecification.OneSidedExample
namespace Walk
theorem _root_.solution {s t : Vertex} {d : Alphabet} {w : Word Alphabet}
    (h : Walk s (d :: w) t) : d :: w ∈ positiveWordCover w.length := by
  cases h with
  | cons he hw =>
    simp only [positiveWordCover, Finset.mem_union, Finset.mem_image]
    cases he with
    | qa i => exact Or.inl (Or.inl ⟨w, hw.mem_qCover, rfl⟩)
    | qb i => exact Or.inl (Or.inr ⟨w, hw.mem_pCover, rfl⟩)
    | pa => exact Or.inl (Or.inl ⟨w, hw.mem_qCover, rfl⟩)
    | pc i => exact Or.inr ⟨w, mem_vertexWords.mpr ⟨rfl, _, hw⟩, rfl⟩
    | pb i => exact Or.inl (Or.inr ⟨w, hw.mem_pCover, rfl⟩)
end Walk
end BalanceSpecification.OneSidedExample
