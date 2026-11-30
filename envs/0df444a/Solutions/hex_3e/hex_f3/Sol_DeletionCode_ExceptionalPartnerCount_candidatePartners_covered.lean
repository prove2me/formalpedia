-- Prove2me | solution 1 for DeletionCode.ExceptionalPartnerCount.candidatePartners_covered
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-19T07:10:46.706999+00:00
-- url     : https://prove2.me/submissions/54f82420-1b55-45bb-a4d8-b332f5411c55

import Definitions.hex_f3.hex_cf.Def_DeletionCode_AnchorRecords
import Definitions.hex_b1.hex_59.Def_DeletionCode_TaggedAnchorCount
import Definitions.hex_e9.hex_30.Def_DeletionCode_ExceptionalProbability
import Definitions.hex_15.hex_ff.Def_DeletionCode_ExceptionalCountArithmetic
import Definitions.hex_58.hex_bb.Def_DeletionCode_ExceptionalPartnerCount
import Theorems.hex_a0.hex_27.Thm_DeletionCode_ExceptionalPartnerCount_decodeWord_eq
import Theorems.hex_34.hex_64.Thm_DeletionCode_ExceptionalPartnerCount_bad_record_of_not_separated
import Theorems.hex_2d.hex_3a.Thm_DeletionCode_AlignmentTrace_Trace_source_length
import Theorems.hex_9e.hex_23.Thm_DeletionCode_AnchorRecords_decode_encode
import Theorems.hex_7d.hex_fb.Thm_DeletionCode_AnchorRecords_exists_finite_record
import Theorems.hex_e4.hex_e4.Thm_DeletionCode_AnchorRecords_target_eq_source_of_zero
import Theorems.hex_ef.hex_19.Thm_DeletionCode_ConnectedBlocks_RuleAdjacent_symm
import Theorems.hex_8c.hex_2a.Thm_DeletionCode_EditAlignment_Script_trans
import Theorems.hex_44.hex_96.Thm_DeletionCode_ExceptionalProbability_mem_candidatePartners
attribute [local simp] DeletionCode.ExceptionalProbability.mem_candidatePartners



set_option autoImplicit true
open DeletionCode DeletionCode.ExceptionalPartnerCount
open HeaderRecovery TaggedAnchorCount AlignmentTrace FiniteConflictGraph TraceEditData
open ExceptionalProbability ExceptionalCountArithmetic
open scoped BigOperators
namespace DeletionCode.ExceptionalPartnerCount
theorem _root_.solution {n : ℕ} (t k : ℕ) (x : Bits n) :
    candidatePartners t k x ⊆ shortPartners t x ∪ fullPartners t k x := by
  classical
  intro y hy
  obtain ⟨hxy, d, trace, hs, ht, hd, hi, hcase⟩ :=
    (mem_candidatePartners t k x y).mp hy
  have hdpos : 1 ≤ d := by
    by_contra h
    have hzero : d = 0 := by omega
    have hz := AnchorRecords.target_eq_source_of_zero trace (hd.trans hzero) (hi.trans hzero)
    rw [hs, ht] at hz
    exact hxy (List.ofFn_injective hz).symm
  have hlen : trace.source.length = n := by rw [hs, List.length_ofFn]
  obtain ⟨anchors, data, hrecord⟩ := AnchorRecords.exists_finite_record trace n d hlen hd hi hdpos
  let record : Record n (2 * d) := (anchors, data)
  have hp : packets record = AnchorRecords.encode trace := hrecord
  have hdecode : decodeWord x record = y := by
    apply decodeWord_eq
    rw [hp, ← hs, AnchorRecords.decode_encode, ht]
  rcases hcase with hshort | ⟨hfull, hnot⟩
  · apply Finset.mem_union_left
    apply Finset.mem_biUnion.mpr
    exact ⟨d, Finset.mem_range.mpr hshort, Finset.mem_image.mpr ⟨record, Finset.mem_univ _, hdecode⟩⟩
  · subst t
    apply Finset.mem_union_right
    apply Finset.mem_image.mpr
    refine ⟨record, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hdecode⟩
    have hm : trace.matchedCount = n - d := by
      have h := trace.source_length
      omega
    rw [← hm]
    exact bad_record_of_not_separated trace record hp hnot
end DeletionCode.ExceptionalPartnerCount
