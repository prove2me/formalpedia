-- Prove2me | solution 1 for QEC.Bounds.BPTSquareLattice.squarePartitionC_card_mul_envelope_sq_le_of_regularSquare
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-19T09:00:21.937104+00:00
-- url     : https://prove2.me/submissions/11ab8b59-59bb-43a3-97e5-3aeb47837ddc

import Definitions.hex_3f.hex_82.Def_QEC_Bounds_GeometricLocalityTradeoff_BlockRecursion
import Definitions.hex_2f.hex_7f.Def_QEC_Bounds_BPTSeparatedUnion
import Definitions.hex_c1.hex_38.Def_QEC_Bounds_GeometricLocalityTradeoff_SquarePartition
import Theorems.hex_9c.hex_41.Thm_QEC_Bounds_BPTSquareLattice_mem_rectangle_iff
import Theorems.hex_45.hex_2e.Thm_QEC_Bounds_BPTSquareLattice_squarePartitionC_card_le_openGrid_four_mul_sq
import Theorems.hex_17.hex_c8.Thm_QEC_Bounds_BPTSquareLattice_siteCount_eq_rows_mul_columns
import Theorems.hex_07.hex_68.Thm_QEC_Bounds_BPTCommutingProjectorModel_isotypicSectorBlockTransportLeft_toLinearEquiv_apply_tmul_of_apply_eq
import Theorems.hex_b2.hex_91.Thm_QEC_Bounds_BPTCommutingProjectorModel_jointBCSectorEmbeddingLeft_apply_tmul
import Theorems.hex_13.hex_8e.Thm_QEC_Bounds_BPTCommutingProjectorModel_jointBCSectorEmbeddingRight_apply_tmul
import Theorems.hex_36.hex_63.Thm_QEC_Bounds_BPTCommutingProjectorModel_mem_regionSubsystem_selected_iff
import Theorems.hex_3b.hex_33.Thm_QEC_Bounds_BPTCommutingProjectorModel_productBlockRegrouping_apply_tmul
import Theorems.hex_0f.hex_89.Thm_QEC_Bounds_BPTCommutingProjectorModel_productBlockRegrouping_apply_tmul_tmul
import Theorems.hex_e0.hex_d2.Thm_QEC_Bounds_BPTCommutingProjectorModel_regionSubsystem_selected
import Theorems.hex_5a.hex_ba.Thm_QEC_Coding_ChainComplexData_pureZLogicalQuotientEquivMiddleHomology_mk
import Theorems.hex_15.hex_1b.Thm_QEC_Semantics_DensityOperator_pureOfNonzero_apply
import Theorems.hex_66.hex_69.Thm_QEC_Semantics_DensityOperator_pureOfNonzero_toOperator
import Theorems.hex_34.hex_06.Thm_QEC_Semantics_DensityOperator_tensorDensity_toOperator
import Theorems.hex_74.hex_6e.Thm_QEC_Semantics_FiniteMatrixEntropy_log2Matrix_apply
import Theorems.hex_90.hex_7a.Thm_QEC_Semantics_FiniteMatrixEntropy_logMatrix_apply
import Theorems.hex_e1.hex_98.Thm_QEC_Semantics_FiniteSubsystem_card_complementCoordinates
import Theorems.hex_9a.hex_13.Thm_QEC_Semantics_FiniteSubsystem_card_selectedCoordinates
import Theorems.hex_0f.hex_78.Thm_QEC_Semantics_FiniteSubsystem_extendLocal_apply_localEmbedding
import Theorems.hex_09.hex_f3.Thm_QEC_Semantics_FiniteSubsystem_localEmbedding_apply
import Theorems.hex_66.hex_50.Thm_QEC_Semantics_FiniteSubsystem_selectedPartialTrace_toLinearMap
import Theorems.hex_7c.hex_8d.Thm_QEC_Semantics_OperatorMatrix_matrixUnit_apply
import Theorems.hex_9b.hex_1a.Thm_QEC_Semantics_QuantumChannel_comp_apply
import Theorems.hex_e5.hex_80.Thm_QEC_Semantics_QuantumChannel_id_apply
import Theorems.hex_55.hex_bb.Thm_QEC_Semantics_Qubit_localXSupport_apply
import Theorems.hex_b3.hex_00.Thm_QEC_Semantics_Qubit_localZSupport_apply
import Theorems.hex_a9.hex_33.Thm_QEC_Semantics_QuditSubsystem_additionalRetainedFactorSwap_apply_tmul
import Theorems.hex_0d.hex_8d.Thm_QEC_Semantics_QuditSubsystem_registerFactorizationWithReference_apply_tmul
import Theorems.hex_58.hex_f5.Thm_QEC_Semantics_QuditSubsystem_replacementFactorizedKraus_operator
import Theorems.hex_52.hex_8c.Thm_QEC_Semantics_QuditSubsystem_selectedReferenceReordering_apply_tmul
import Theorems.hex_6c.hex_00.Thm_QEC_Semantics_QuditSubsystem_selectedReferenceTransport_apply_tmul
import Theorems.hex_4d.hex_5b.Thm_QEC_Semantics_UnitaryTransport_conjDensity_apply
import Theorems.hex_8a.hex_12.Thm_QEC_Semantics_UnitaryTransport_conjDensity_toOperator
import Theorems.hex_ff.hex_7b.Thm_QEC_Semantics_partialTraceRightRaw_cptp_toLinearMap
import Theorems.hex_b7.hex_da.Thm_QEC_Semantics_partialTraceRightRaw_mapDensity_toOperator
attribute [local simp] QEC.Bounds.BPTCommutingProjectorModel.isotypicSectorBlockTransportLeft_toLinearEquiv_apply_tmul_of_apply_eq
attribute [local simp] QEC.Bounds.BPTCommutingProjectorModel.jointBCSectorEmbeddingLeft_apply_tmul
attribute [local simp] QEC.Bounds.BPTCommutingProjectorModel.jointBCSectorEmbeddingRight_apply_tmul
attribute [local simp] QEC.Bounds.BPTCommutingProjectorModel.mem_regionSubsystem_selected_iff
attribute [local simp] QEC.Bounds.BPTCommutingProjectorModel.productBlockRegrouping_apply_tmul
attribute [local simp] QEC.Bounds.BPTCommutingProjectorModel.productBlockRegrouping_apply_tmul_tmul
attribute [local simp] QEC.Bounds.BPTCommutingProjectorModel.regionSubsystem_selected
attribute [local simp] QEC.Coding.ChainComplexData.pureZLogicalQuotientEquivMiddleHomology_mk
attribute [local simp] QEC.Semantics.DensityOperator.pureOfNonzero_apply
attribute [local simp] QEC.Semantics.DensityOperator.pureOfNonzero_toOperator
attribute [local simp] QEC.Semantics.DensityOperator.tensorDensity_toOperator
attribute [local simp] QEC.Semantics.FiniteMatrixEntropy.log2Matrix_apply
attribute [local simp] QEC.Semantics.FiniteMatrixEntropy.logMatrix_apply
attribute [local simp] QEC.Semantics.FiniteSubsystem.card_complementCoordinates
attribute [local simp] QEC.Semantics.FiniteSubsystem.card_selectedCoordinates
attribute [local simp] QEC.Semantics.FiniteSubsystem.extendLocal_apply_localEmbedding
attribute [local simp] QEC.Semantics.FiniteSubsystem.localEmbedding_apply
attribute [local simp] QEC.Semantics.FiniteSubsystem.selectedPartialTrace_toLinearMap
attribute [local simp] QEC.Semantics.OperatorMatrix.matrixUnit_apply
attribute [local simp] QEC.Semantics.QuantumChannel.comp_apply
attribute [local simp] QEC.Semantics.QuantumChannel.id_apply
attribute [local simp] QEC.Semantics.Qubit.localXSupport_apply
attribute [local simp] QEC.Semantics.Qubit.localZSupport_apply
attribute [local simp] QEC.Semantics.QuditSubsystem.additionalRetainedFactorSwap_apply_tmul
attribute [local simp] QEC.Semantics.QuditSubsystem.registerFactorizationWithReference_apply_tmul
attribute [local simp] QEC.Semantics.QuditSubsystem.replacementFactorizedKraus_operator
attribute [local simp] QEC.Semantics.QuditSubsystem.selectedReferenceReordering_apply_tmul
attribute [local simp] QEC.Semantics.QuditSubsystem.selectedReferenceTransport_apply_tmul
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_apply
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_toOperator
attribute [local simp] QEC.Semantics.partialTraceRightRaw_cptp_toLinearMap
attribute [local simp] QEC.Semantics.partialTraceRightRaw_mapDensity_toOperator


attribute [local simp] QEC.Bounds.BPTSquareLattice.mem_rectangle_iff

set_option autoImplicit false
noncomputable section
open QEC
open QEC.Bounds
open Classical
open Semantics
universe u v
open QEC.Bounds.BPTSquareLattice
namespace QEC.Bounds.BPTSquareLattice
theorem _root_.solution
    (L : BPTSquareLattice) {blockWidth margin envelopeWidth : Nat}
    (hblockWidth : 0 < blockWidth) (hmargin : margin + margin ≤ blockWidth)
    (henvelope : blockWidth + margin + margin = envelopeWidth)
    (hregular : L.rows = L.columns) (hblockLeSide : blockWidth ≤ L.rows) :
    (L.squarePartitionC blockWidth margin).card * (envelopeWidth * envelopeWidth) ≤
      64 * margin * margin * L.siteCount := by
  let side := L.rows
  let tileCount := (side - 1) / blockWidth + 1
  have hcount := L.squarePartitionC_card_le_openGrid_four_mul_sq (margin := margin)
    hblockWidth (by omega)
  have hcountSquare : (L.squarePartitionC blockWidth margin).card ≤
      (tileCount * tileCount) * (4 * margin * margin) := by
    simpa [side, tileCount, hregular] using hcount
  have htileCountWidth : tileCount * blockWidth ≤ 2 * side := by
    have hdiv : ((side - 1) / blockWidth) * blockWidth ≤ side - 1 :=
      Nat.div_mul_le_self _ _
    have hsidePositive : 0 < side := L.rows_positive
    calc
      tileCount * blockWidth = ((side - 1) / blockWidth) * blockWidth + blockWidth := by
        dsimp [tileCount]
        ring
      _ ≤ (side - 1) + blockWidth := Nat.add_le_add_right hdiv _
      _ ≤ 2 * side := by omega
  have htileCountWidthSq :
      (tileCount * tileCount) * (blockWidth * blockWidth) ≤ (2 * side) * (2 * side) := by
    calc
      (tileCount * tileCount) * (blockWidth * blockWidth) =
          (tileCount * blockWidth) * (tileCount * blockWidth) := by ring
      _ ≤ (2 * side) * (2 * side) := Nat.mul_le_mul htileCountWidth htileCountWidth
  have henvelopeLe : envelopeWidth ≤ 2 * blockWidth := by omega
  have henvelopeSq : envelopeWidth * envelopeWidth ≤
      (2 * blockWidth) * (2 * blockWidth) :=
    Nat.mul_le_mul henvelopeLe henvelopeLe
  have hsites : L.siteCount = side * side := by
    dsimp [side]
    rw [siteCount_eq_rows_mul_columns, hregular]
  calc
    (L.squarePartitionC blockWidth margin).card * (envelopeWidth * envelopeWidth) ≤
        ((tileCount * tileCount) * (4 * margin * margin)) *
          ((2 * blockWidth) * (2 * blockWidth)) := by
      exact Nat.mul_le_mul hcountSquare henvelopeSq
    _ = 16 * margin * margin *
          ((tileCount * tileCount) * (blockWidth * blockWidth)) := by ring
    _ ≤ 16 * margin * margin * ((2 * side) * (2 * side)) :=
      Nat.mul_le_mul_left _ htileCountWidthSq
    _ = 64 * margin * margin * (side * side) := by ring
    _ = 64 * margin * margin * L.siteCount := by rw [hsites]
end QEC.Bounds.BPTSquareLattice
