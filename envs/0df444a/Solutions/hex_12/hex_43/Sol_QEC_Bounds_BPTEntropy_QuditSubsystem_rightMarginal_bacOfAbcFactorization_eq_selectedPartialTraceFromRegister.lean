-- Prove2me | solution 1 for QEC.Bounds.BPTEntropy.QuditSubsystem.rightMarginal_bacOfAbcFactorization_eq_selectedPartialTraceFromRegister
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T16:34:41.190601+00:00
-- url     : https://prove2.me/submissions/be59a207-8b12-4a7a-a2b5-355ffaac0aa8

import Definitions.hex_ef.hex_ef.Def_QEC_Bounds_GeometricLocalityTradeoff_Model
import Definitions.hex_f6.hex_bf.Def_QEC_Semantics_Entropy_Subadditivity
import Definitions.hex_f5.hex_96.Def_QEC_Semantics_ErrorCorrection_ReferenceDecoupling
import Definitions.hex_ab.hex_79.Def_QEC_Bounds_GeometricLocalityTradeoff_Entropy
import Theorems.hex_cf.hex_f5.Thm_QEC_Bounds_BPTEntropy_QuditSubsystem_abcFactorization_apply_basis
import Theorems.hex_95.hex_3b.Thm_QEC_Bounds_BPTEntropy_QuditSubsystem_complementBACFactorization_apply_basis
import Theorems.hex_97.hex_0b.Thm_QEC_Bounds_BPTEntropy_QuditSubsystem_splitComplementBACLabel_splitLabel
import Theorems.hex_36.hex_63.Thm_QEC_Bounds_BPTCommutingProjectorModel_mem_regionSubsystem_selected_iff
import Theorems.hex_e0.hex_d2.Thm_QEC_Bounds_BPTCommutingProjectorModel_regionSubsystem_selected
import Theorems.hex_5a.hex_ba.Thm_QEC_Coding_ChainComplexData_pureZLogicalQuotientEquivMiddleHomology_mk
import Theorems.hex_eb.hex_ff.Thm_QEC_Semantics_DensityOperator_ext_toOperator
import Theorems.hex_15.hex_1b.Thm_QEC_Semantics_DensityOperator_pureOfNonzero_apply
import Theorems.hex_66.hex_69.Thm_QEC_Semantics_DensityOperator_pureOfNonzero_toOperator
import Theorems.hex_34.hex_06.Thm_QEC_Semantics_DensityOperator_tensorDensity_toOperator
import Theorems.hex_74.hex_6e.Thm_QEC_Semantics_FiniteMatrixEntropy_log2Matrix_apply
import Theorems.hex_90.hex_7a.Thm_QEC_Semantics_FiniteMatrixEntropy_logMatrix_apply
import Theorems.hex_e1.hex_98.Thm_QEC_Semantics_FiniteSubsystem_card_complementCoordinates
import Theorems.hex_9a.hex_13.Thm_QEC_Semantics_FiniteSubsystem_card_selectedCoordinates
import Theorems.hex_0f.hex_78.Thm_QEC_Semantics_FiniteSubsystem_extendLocal_apply_localEmbedding
import Theorems.hex_09.hex_f3.Thm_QEC_Semantics_FiniteSubsystem_localEmbedding_apply
import Theorems.hex_6f.hex_f9.Thm_QEC_Semantics_FiniteSubsystem_registerFactorization_apply_basis
import Theorems.hex_66.hex_50.Thm_QEC_Semantics_FiniteSubsystem_selectedPartialTrace_toLinearMap
import Theorems.hex_7c.hex_8d.Thm_QEC_Semantics_OperatorMatrix_matrixUnit_apply
import Theorems.hex_9b.hex_1a.Thm_QEC_Semantics_QuantumChannel_comp_apply
import Theorems.hex_e5.hex_80.Thm_QEC_Semantics_QuantumChannel_id_apply
import Theorems.hex_55.hex_bb.Thm_QEC_Semantics_Qubit_localXSupport_apply
import Theorems.hex_b3.hex_00.Thm_QEC_Semantics_Qubit_localZSupport_apply
import Theorems.hex_a9.hex_33.Thm_QEC_Semantics_QuditSubsystem_additionalRetainedFactorSwap_apply_tmul
import Theorems.hex_d4.hex_69.Thm_QEC_Semantics_QuditSubsystem_conjOperator_rankOne
import Theorems.hex_60.hex_61.Thm_QEC_Semantics_QuditSubsystem_linearMap_ext_of_rankOne_basis
import Theorems.hex_1c.hex_93.Thm_QEC_Semantics_QuditSubsystem_partialTraceRightRaw_rankOne_tmul
import Theorems.hex_0d.hex_8d.Thm_QEC_Semantics_QuditSubsystem_registerFactorizationWithReference_apply_tmul
import Theorems.hex_1f.hex_11.Thm_QEC_Semantics_QuditSubsystem_registerFactorization_apply_basis
import Theorems.hex_52.hex_8c.Thm_QEC_Semantics_QuditSubsystem_selectedReferenceReordering_apply_tmul
import Theorems.hex_6c.hex_00.Thm_QEC_Semantics_QuditSubsystem_selectedReferenceTransport_apply_tmul
import Theorems.hex_4d.hex_5b.Thm_QEC_Semantics_UnitaryTransport_conjDensity_apply
import Theorems.hex_8a.hex_12.Thm_QEC_Semantics_UnitaryTransport_conjDensity_toOperator
import Theorems.hex_ff.hex_7b.Thm_QEC_Semantics_partialTraceRightRaw_cptp_toLinearMap
import Theorems.hex_b7.hex_da.Thm_QEC_Semantics_partialTraceRightRaw_mapDensity_toOperator
attribute [local simp] QEC.Bounds.BPTCommutingProjectorModel.mem_regionSubsystem_selected_iff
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
attribute [local simp] QEC.Semantics.QuditSubsystem.selectedReferenceReordering_apply_tmul
attribute [local simp] QEC.Semantics.QuditSubsystem.selectedReferenceTransport_apply_tmul
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_apply
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_toOperator
attribute [local simp] QEC.Semantics.partialTraceRightRaw_cptp_toLinearMap
attribute [local simp] QEC.Semantics.partialTraceRightRaw_mapDensity_toOperator



set_option autoImplicit false
noncomputable section
open QEC
open QEC.Bounds
open scoped TensorProduct
open QEC.Bounds.BPTEntropy
open Semantics
open Semantics.DensityOperator
universe u
open QEC.Bounds.BPTEntropy.QuditSubsystem
variable {ι : Type u} [Fintype ι] [DecidableEq ι] {q : ι -> Nat}
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
namespace QEC.Bounds.BPTEntropy.QuditSubsystem
theorem _root_.solution
    (S T : QuditSubsystem q) (hST : Disjoint S.selected T.selected)
    (rho : DensityOperator (Qudit.QuditRegister q)) :
    rightMarginal
      ((abcToBac S.selectedSystem T.selectedSystem (unionSubsystem S T).complementSystem).conjDensity
        ((abcFactorization S T hST).conjDensity rho)) =
      T.selectedPartialTraceFromRegister.mapDensity rho := by
  apply DensityOperator.ext_toOperator
  let basis := EuclideanSpace.basisFun (Qudit.Label q) Complex
  let C := (unionSubsystem S T).complementSystem
  let Phi : Operator (Qudit.QuditRegister q) →ₗ[Complex] Operator T.selectedSystem :=
    (partialTraceRightRaw T.selectedSystem (CompositeSystem S.selectedSystem C)).comp
      ((abcToBac S.selectedSystem T.selectedSystem C).conjOperatorLinearMap.comp
        (abcFactorization S T hST).conjOperatorLinearMap)
  let Psi : Operator (Qudit.QuditRegister q) →ₗ[Complex] Operator T.selectedSystem :=
    T.selectedPartialTraceFromRegister.toLinearMap
  have hmaps : Phi = Psi := by
    apply Semantics.QuditSubsystem.linearMap_ext_of_rankOne_basis basis Phi Psi
    intro x y
    simp only [Phi, Psi, LinearMap.comp_apply]
    change partialTraceRightRaw T.selectedSystem (CompositeSystem S.selectedSystem C)
        ((abcToBac S.selectedSystem T.selectedSystem C).conjOperator
          ((abcFactorization S T hST).conjOperator
            (InnerProductSpace.rankOne Complex (basis x) (basis y)).toLinearMap)) =
      T.selectedPartialTraceFromRegister
        (InnerProductSpace.rankOne Complex (basis x) (basis y)).toLinearMap
    rw [Semantics.QuditSubsystem.conjOperator_rankOne]
    rw [abcFactorization_apply_basis S T hST x, abcFactorization_apply_basis S T hST y]
    rw [Semantics.QuditSubsystem.conjOperator_rankOne]
    simp only [abcToBac_apply_tmul]
    rw [Semantics.QuditSubsystem.partialTraceRightRaw_rankOne_tmul]
    rw [TensorProduct.inner_tmul]
    change _ = partialTraceRightRaw T.selectedSystem T.complementSystem
      (T.registerFactorization.conjOperator
        (InnerProductSpace.rankOne Complex (basis x) (basis y)).toLinearMap)
    rw [Semantics.QuditSubsystem.conjOperator_rankOne]
    rw [T.registerFactorization_apply_basis x, T.registerFactorization_apply_basis y]
    rw [Semantics.QuditSubsystem.partialTraceRightRaw_rankOne_tmul]
    have hinner :
        inner Complex
          ((EuclideanSpace.basisFun (Qudit.Label S.selectedDimensions) Complex
            (splitABCLabel S T y).1) ⊗ₜ[Complex]
            (EuclideanSpace.basisFun (Qudit.Label (unionSubsystem S T).complementDimensions)
              Complex (splitABCLabel S T y).2.2))
          ((EuclideanSpace.basisFun (Qudit.Label S.selectedDimensions) Complex
            (splitABCLabel S T x).1) ⊗ₜ[Complex]
            (EuclideanSpace.basisFun (Qudit.Label (unionSubsystem S T).complementDimensions)
              Complex (splitABCLabel S T x).2.2)) =
          inner Complex
            (EuclideanSpace.basisFun (Qudit.Label T.complementDimensions) Complex
              (T.splitLabel y).2)
            (EuclideanSpace.basisFun (Qudit.Label T.complementDimensions) Complex
              (T.splitLabel x).2) := by
      rw [← (complementBACFactorization S T hST).map_inner]
      rw [complementBACFactorization_apply_basis,
        complementBACFactorization_apply_basis]
      rw [splitComplementBACLabel_splitLabel, splitComplementBACLabel_splitLabel]
    rw [← TensorProduct.inner_tmul]
    rw [hinner]
    rfl
  exact LinearMap.congr_fun hmaps rho.toOperator
end QEC.Bounds.BPTEntropy.QuditSubsystem
