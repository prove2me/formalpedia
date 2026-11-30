-- Prove2me | solution 1 for DeletionCode.AnchorRecords.decodeFrom_encodeFrom
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-19T06:57:44.924331+00:00
-- url     : https://prove2.me/submissions/cf74b30e-823c-429c-bf60-fc91aa9b0912

import Definitions.hex_a1.hex_ca.Def_DeletionCode_TraceEditData
import Definitions.hex_d0.hex_79.Def_DeletionCode_TraceSeparation
import Mathlib.Data.List.OfFn
import Definitions.hex_f3.hex_cf.Def_DeletionCode_AnchorRecords
import Theorems.hex_ff.hex_68.Thm_DeletionCode_AnchorRecords_encodeFrom_anchor_bounds
import Theorems.hex_62.hex_ed.Thm_DeletionCode_AlignmentTrace_Trace_matchedAnchor_end
import Theorems.hex_4a.hex_48.Thm_DeletionCode_AlignmentTrace_Trace_matchedAnchor_zero
import Theorems.hex_1c.hex_8f.Thm_DeletionCode_BlockPartition_mem_attachedBlocks
import Theorems.hex_43.hex_66.Thm_DeletionCode_BlockPartition_mem_blockOf
import Theorems.hex_09.hex_a3.Thm_DeletionCode_BlockPartition_mem_blocks
import Theorems.hex_8e.hex_f0.Thm_DeletionCode_CatalogueAlgebra_rational_neg
import Theorems.hex_83.hex_83.Thm_DeletionCode_CatalogueAlgebra_rational_zero
import Theorems.hex_e6.hex_bc.Thm_DeletionCode_ComponentFibers_mem_fiber
import Theorems.hex_a6.hex_5b.Thm_DeletionCode_FiniteRelationBlocks_mem_selectedBlocks
import Theorems.hex_d5.hex_c4.Thm_DeletionCode_FiniteWalkRules_rational_step
import Theorems.hex_7a.hex_6e.Thm_DeletionCode_FiniteWalkRules_selectedRules_empty
import Theorems.hex_3c.hex_5f.Thm_DeletionCode_FiniteWalkRules_selectedRules_insert
import Theorems.hex_1b.hex_93.Thm_DeletionCode_SupportInclusion_supportComponentMap_mk
attribute [local simp] DeletionCode.AlignmentTrace.Trace.matchedAnchor_end
attribute [local simp] DeletionCode.AlignmentTrace.Trace.matchedAnchor_zero
attribute [local simp] DeletionCode.BlockPartition.mem_attachedBlocks
attribute [local simp] DeletionCode.BlockPartition.mem_blockOf
attribute [local simp] DeletionCode.BlockPartition.mem_blocks
attribute [local simp] DeletionCode.CatalogueAlgebra.rational_neg
attribute [local simp] DeletionCode.CatalogueAlgebra.rational_zero
attribute [local simp] DeletionCode.ComponentFibers.mem_fiber
attribute [local simp] DeletionCode.FiniteRelationBlocks.mem_selectedBlocks
attribute [local simp] DeletionCode.FiniteWalkRules.rational_step
attribute [local simp] DeletionCode.FiniteWalkRules.selectedRules_empty
attribute [local simp] DeletionCode.FiniteWalkRules.selectedRules_insert
attribute [local simp] DeletionCode.SupportInclusion.supportComponentMap_mk


section
namespace DeletionCode.AnchorRecords
open AlignmentTrace TraceEditData
private theorem decodeFrom_matched (m : ℕ) (bit : Bool) (source : List Bool)
    (packets : List Packet) (hanchor : ∀ p ∈ packets, m + 1 ≤ p.1) :
    decodeFrom m (bit :: source) packets = bit :: decodeFrom (m + 1) source packets := by
  cases packets with
  | nil => rfl
  | cons packet rest =>
    obtain ⟨anchor, side, inserted⟩ := packet
    have ha : m + 1 ≤ anchor := hanchor _ (List.mem_cons_self ..)
    have hgap : anchor - m = (anchor - (m + 1)) + 1 := by omega
    cases side <;> simp [decodeFrom, hgap, Nat.add_assoc]
end DeletionCode.AnchorRecords
end

set_option autoImplicit true
open DeletionCode DeletionCode.AnchorRecords
open AlignmentTrace TraceEditData
namespace DeletionCode.AnchorRecords
theorem _root_.solution (trace : Trace) (m : ℕ) :
    decodeFrom m trace.source (encodeFrom m trace) = trace.target := by
  induction trace generalizing m with
  | nil => rfl
  | cons col rest ih =>
    cases col with
    | matched bit =>
      change decodeFrom m (bit :: Trace.source rest) (encodeFrom (m + 1) rest) =
        bit :: Trace.target rest
      rw [decodeFrom_matched m bit (Trace.source rest) (encodeFrom (m + 1) rest)
        (fun p hp => (encodeFrom_anchor_bounds rest (m + 1) p hp).1), ih]
    | deletion bit =>
      simp [encodeFrom, decodeFrom, Trace.source, Trace.target, ih]
    | insertion bit =>
      simp [encodeFrom, decodeFrom, Trace.source, Trace.target, ih]
end DeletionCode.AnchorRecords
