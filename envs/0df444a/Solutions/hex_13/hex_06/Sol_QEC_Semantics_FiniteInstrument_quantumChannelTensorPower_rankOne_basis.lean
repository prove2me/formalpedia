-- Prove2me | solution 1 for QEC.Semantics.FiniteInstrument.quantumChannelTensorPower_rankOne_basis
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T20:27:24.710193+00:00
-- url     : https://prove2.me/submissions/a2ec73b8-a2a6-497c-ac40-d0320ab8e400

import Definitions.hex_cd.hex_a0.Def_QEC_Semantics_Instruments_TensorPower_ChannelProduct
import Definitions.hex_b2.hex_e9.Def_QEC_Semantics_Entropy_Purification
import Definitions.hex_62.hex_bb.Def_QEC_Semantics_Instruments_TensorPower_ChannelProductFunctorial
import Theorems.hex_4f.hex_a1.Thm_QEC_Semantics_FiniteInstrument_tensorPowerHistoryAt_map
import Theorems.hex_25.hex_4a.Thm_QEC_Semantics_FiniteInstrument_tensor_inducedMap_tensorMap
import Theorems.hex_34.hex_06.Thm_QEC_Semantics_DensityOperator_tensorDensity_toOperator
import Theorems.hex_d6.hex_5e.Thm_QEC_Semantics_FiniteInstrument_conditionalDensity_toOperator
import Theorems.hex_32.hex_2f.Thm_QEC_Semantics_FiniteInstrument_fixedDensityReplacementSwap_apply_tmul
import Theorems.hex_0d.hex_a6.Thm_QEC_Semantics_FiniteInstrument_mem_tensorPowerAcceptedIndices
import Theorems.hex_14.hex_c8.Thm_QEC_Semantics_FiniteInstrument_mem_tensorPowerObservedAcceptedIndices
import Theorems.hex_96.hex_99.Thm_QEC_Semantics_FiniteInstrument_rawBranchOperator_apply
import Theorems.hex_72.hex_3e.Thm_QEC_Semantics_FiniteInstrument_tensorPowerBasis_succ_apply
import Theorems.hex_af.hex_96.Thm_QEC_Semantics_FiniteInstrument_tensorPowerBasis_zero_apply
import Theorems.hex_1a.hex_d4.Thm_QEC_Semantics_FiniteInstrument_tensorPowerQubitBitstringEquiv_apply
import Theorems.hex_16.hex_91.Thm_QEC_Semantics_FiniteInstrument_tensorPowerQubitRegisterTransport_apply_basis
import Theorems.hex_7f.hex_d5.Thm_QEC_Semantics_FiniteInstrument_tensorPowerSelectedPartialTraceChannel_apply
import Theorems.hex_ba.hex_68.Thm_QEC_Semantics_FiniteInstrument_tensorPowerSelectedRegisterReindex_apply_basis
import Theorems.hex_e1.hex_98.Thm_QEC_Semantics_FiniteSubsystem_card_complementCoordinates
import Theorems.hex_9a.hex_13.Thm_QEC_Semantics_FiniteSubsystem_card_selectedCoordinates
import Theorems.hex_0f.hex_78.Thm_QEC_Semantics_FiniteSubsystem_extendLocal_apply_localEmbedding
import Theorems.hex_09.hex_f3.Thm_QEC_Semantics_FiniteSubsystem_localEmbedding_apply
import Theorems.hex_66.hex_50.Thm_QEC_Semantics_FiniteSubsystem_selectedPartialTrace_toLinearMap
import Theorems.hex_7c.hex_8d.Thm_QEC_Semantics_OperatorMatrix_matrixUnit_apply
import Theorems.hex_9b.hex_1a.Thm_QEC_Semantics_QuantumChannel_comp_apply
import Theorems.hex_e5.hex_80.Thm_QEC_Semantics_QuantumChannel_id_apply
import Theorems.hex_57.hex_e1.Thm_QEC_Semantics_QuantumChannel_toFiniteInstrument_inducedMap_apply
import Theorems.hex_55.hex_bb.Thm_QEC_Semantics_Qubit_localXSupport_apply
import Theorems.hex_b3.hex_00.Thm_QEC_Semantics_Qubit_localZSupport_apply
import Theorems.hex_a9.hex_33.Thm_QEC_Semantics_QuditSubsystem_additionalRetainedFactorSwap_apply_tmul
import Theorems.hex_4d.hex_5b.Thm_QEC_Semantics_UnitaryTransport_conjDensity_apply
import Theorems.hex_8a.hex_12.Thm_QEC_Semantics_UnitaryTransport_conjDensity_toOperator
import Theorems.hex_ff.hex_7b.Thm_QEC_Semantics_partialTraceRightRaw_cptp_toLinearMap
import Theorems.hex_b7.hex_da.Thm_QEC_Semantics_partialTraceRightRaw_mapDensity_toOperator
attribute [local simp] QEC.Semantics.DensityOperator.tensorDensity_toOperator
attribute [local simp] QEC.Semantics.FiniteInstrument.conditionalDensity_toOperator
attribute [local simp] QEC.Semantics.FiniteInstrument.fixedDensityReplacementSwap_apply_tmul
attribute [local simp] QEC.Semantics.FiniteInstrument.mem_tensorPowerAcceptedIndices
attribute [local simp] QEC.Semantics.FiniteInstrument.mem_tensorPowerObservedAcceptedIndices
attribute [local simp] QEC.Semantics.FiniteInstrument.rawBranchOperator_apply
attribute [local simp] QEC.Semantics.FiniteInstrument.tensorPowerBasis_succ_apply
attribute [local simp] QEC.Semantics.FiniteInstrument.tensorPowerBasis_zero_apply
attribute [local simp] QEC.Semantics.FiniteInstrument.tensorPowerQubitBitstringEquiv_apply
attribute [local simp] QEC.Semantics.FiniteInstrument.tensorPowerQubitRegisterTransport_apply_basis
attribute [local simp] QEC.Semantics.FiniteInstrument.tensorPowerSelectedPartialTraceChannel_apply
attribute [local simp] QEC.Semantics.FiniteInstrument.tensorPowerSelectedRegisterReindex_apply_basis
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
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_apply
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_toOperator
attribute [local simp] QEC.Semantics.partialTraceRightRaw_cptp_toLinearMap
attribute [local simp] QEC.Semantics.partialTraceRightRaw_mapDensity_toOperator


attribute [local simp] QEC.Semantics.FiniteInstrument.tensorPowerHistoryAt_map

set_option autoImplicit false
universe u v w x y
open QEC
open QEC.Semantics
noncomputable section
open QEC.Semantics.FiniteInstrument
open scoped BigOperators TensorProduct
variable {H K L : Type u}
variable [NormedAddCommGroup H] [InnerProductSpace Complex H]
  [FiniteQuantumSystem H]
variable [NormedAddCommGroup K] [InnerProductSpace Complex K]
  [FiniteQuantumSystem K]
variable [NormedAddCommGroup L] [InnerProductSpace Complex L]
  [FiniteQuantumSystem L]
namespace QEC.Semantics.FiniteInstrument
theorem _root_.solution
    {beta gamma : Type u} [Fintype beta] [Fintype gamma]
    (channel : QuantumChannel H K)
    (sourceBasis : OrthonormalBasis beta Complex H)
    (targetBasis : OrthonormalBasis gamma Complex K)
    (mapIndex : beta → gamma)
    (coefficient : beta → beta → Complex)
    (haction : ∀ left right,
      channel
          (InnerProductSpace.rankOne Complex
            (sourceBasis left) (sourceBasis right)).toLinearMap =
        coefficient left right •
          (InnerProductSpace.rankOne Complex
            (targetBasis (mapIndex left))
            (targetBasis (mapIndex right))).toLinearMap) :
    ∀ attempts
      (left right : tensorPowerHistory beta attempts),
      quantumChannelTensorPower channel attempts
          (InnerProductSpace.rankOne Complex
            (tensorPowerBasis sourceBasis attempts left)
            (tensorPowerBasis sourceBasis attempts right)).toLinearMap =
        (∏ trial : Fin attempts,
          coefficient
            (tensorPowerHistoryAt beta attempts left trial)
            (tensorPowerHistoryAt beta attempts right trial)) •
          (InnerProductSpace.rankOne Complex
            (tensorPowerBasis targetBasis attempts
              (tensorPowerHistoryMap mapIndex attempts left))
            (tensorPowerBasis targetBasis attempts
              (tensorPowerHistoryMap mapIndex attempts right))).toLinearMap := by
  intro attempts
  induction attempts with
  | zero =>
      intro left right
      cases left
      cases right
      simp only [quantumChannelTensorPower, FiniteKrausFamily.toQuantumChannel_apply]
      change tensorUnitInstrument.{u, 0, 0}.kraus.inducedMap
        (InnerProductSpace.rankOne Complex
          (tensorPowerBasis sourceBasis 0 PUnit.unit)
          (tensorPowerBasis sourceBasis 0 PUnit.unit)).toLinearMap = _
      rw [FiniteKrausFamily.inducedMap_apply]
      simp only [tensorUnitInstrument, Fintype.sum_unique, LinearMap.adjoint_one,
        Module.End.one_eq_id, LinearMap.adjoint_id, LinearMap.id_comp, LinearMap.comp_id,
        Fin.prod_univ_zero, one_smul]
      rfl
  | succ attempts ih =>
      rintro ⟨leftHead, leftTail⟩ ⟨rightHead, rightTail⟩
      simp only [quantumChannelTensorPower,
        FiniteKrausFamily.toQuantumChannel_apply]
      rw [tensorPowerBasis_succ_apply, tensorPowerBasis_succ_apply]
      rw [← DensityOperator.tensorMap_rankOne]
      change
        (channel.toFiniteInstrument.tensor
          (channel.toFiniteInstrument.tensorPower attempts)).kraus.inducedMap
            (TensorProduct.map
              (InnerProductSpace.rankOne Complex
                (sourceBasis leftHead) (sourceBasis rightHead)).toLinearMap
              (InnerProductSpace.rankOne Complex
                (tensorPowerBasis sourceBasis attempts leftTail)
                (tensorPowerBasis sourceBasis attempts rightTail)).toLinearMap) = _
      refine (tensor_inducedMap_tensorMap
        channel.toFiniteInstrument
        (channel.toFiniteInstrument.tensorPower attempts) _ _).trans ?_
      rw [QuantumChannel.toFiniteInstrument_inducedMap_apply]
      rw [haction leftHead rightHead]
      change TensorProduct.map
          (coefficient leftHead rightHead •
            (InnerProductSpace.rankOne Complex
              (targetBasis (mapIndex leftHead))
              (targetBasis (mapIndex rightHead))).toLinearMap)
          (quantumChannelTensorPower channel attempts
            (InnerProductSpace.rankOne Complex
              (tensorPowerBasis sourceBasis attempts leftTail)
              (tensorPowerBasis sourceBasis attempts rightTail)).toLinearMap) = _
      rw [ih leftTail rightTail]
      rw [TensorProduct.map_smul_left, TensorProduct.map_smul_right,
        smul_smul]
      rw [DensityOperator.tensorMap_rankOne]
      rw [Fin.prod_univ_succ]
      simp only [tensorPowerHistoryAt, Fin.cases_zero, Fin.cases_succ,
        tensorPowerHistoryMap]
      erw [tensorPowerBasis_succ_apply, tensorPowerBasis_succ_apply]
end QEC.Semantics.FiniteInstrument
