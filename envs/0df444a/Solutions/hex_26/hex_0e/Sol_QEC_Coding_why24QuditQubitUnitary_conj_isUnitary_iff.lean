-- Prove2me | solution 1 for QEC.Coding.why24QuditQubitUnitary_conj_isUnitary_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T13:26:29.720901+00:00
-- url     : https://prove2.me/submissions/f0404305-f456-4e1f-acc1-2afddfe69f6b

import Definitions.hex_f9.hex_59.Def_QEC_Coding_Stabilizer_PauliSemantics
import Definitions.hex_59.hex_d7.Def_QEC_Coding_QuditQubitConversion_SelfDualBasis
import Definitions.hex_23.hex_65.Def_QEC_Coding_QuditQubitConversion_Transport
import Theorems.hex_cf.hex_59.Thm_QEC_Coding_why24QuditZ_apply
import Theorems.hex_5a.hex_ba.Thm_QEC_Coding_ChainComplexData_pureZLogicalQuotientEquivMiddleHomology_mk
import Theorems.hex_15.hex_1b.Thm_QEC_Semantics_DensityOperator_pureOfNonzero_apply
import Theorems.hex_66.hex_69.Thm_QEC_Semantics_DensityOperator_pureOfNonzero_toOperator
import Theorems.hex_7c.hex_8d.Thm_QEC_Semantics_OperatorMatrix_matrixUnit_apply
import Theorems.hex_9b.hex_1a.Thm_QEC_Semantics_QuantumChannel_comp_apply
import Theorems.hex_e5.hex_80.Thm_QEC_Semantics_QuantumChannel_id_apply
import Theorems.hex_55.hex_bb.Thm_QEC_Semantics_Qubit_localXSupport_apply
import Theorems.hex_b3.hex_00.Thm_QEC_Semantics_Qubit_localZSupport_apply
import Theorems.hex_4d.hex_5b.Thm_QEC_Semantics_UnitaryTransport_conjDensity_apply
import Theorems.hex_8a.hex_12.Thm_QEC_Semantics_UnitaryTransport_conjDensity_toOperator
import Theorems.hex_ff.hex_7b.Thm_QEC_Semantics_partialTraceRightRaw_cptp_toLinearMap
import Theorems.hex_b7.hex_da.Thm_QEC_Semantics_partialTraceRightRaw_mapDensity_toOperator
attribute [local simp] QEC.Coding.ChainComplexData.pureZLogicalQuotientEquivMiddleHomology_mk
attribute [local simp] QEC.Semantics.DensityOperator.pureOfNonzero_apply
attribute [local simp] QEC.Semantics.DensityOperator.pureOfNonzero_toOperator
attribute [local simp] QEC.Semantics.OperatorMatrix.matrixUnit_apply
attribute [local simp] QEC.Semantics.QuantumChannel.comp_apply
attribute [local simp] QEC.Semantics.QuantumChannel.id_apply
attribute [local simp] QEC.Semantics.Qubit.localXSupport_apply
attribute [local simp] QEC.Semantics.Qubit.localZSupport_apply
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_apply
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_toOperator
attribute [local simp] QEC.Semantics.partialTraceRightRaw_cptp_toLinearMap
attribute [local simp] QEC.Semantics.partialTraceRightRaw_mapDensity_toOperator


attribute [local simp] QEC.Coding.why24QuditZ_apply
section
noncomputable section
namespace QEC.Coding
open scoped BigOperators
private theorem why24IsUnitary_conjOperator
    {H K : Type} [NormedAddCommGroup H] [InnerProductSpace Complex H]
    [Semantics.FiniteQuantumSystem H] [NormedAddCommGroup K] [InnerProductSpace Complex K]
    [Semantics.FiniteQuantumSystem K] (U : Semantics.UnitaryTransport H K)
    {C : Semantics.Operator H} (hC : Why24IsUnitary C) :
    Why24IsUnitary (U.conjOperator C) := by
  intro x y
  rw [Semantics.UnitaryTransport.conjOperator_apply,
    Semantics.UnitaryTransport.conjOperator_apply]
  calc
    inner Complex (U (C (U.toLinearEquiv.symm x))) (U (C (U.toLinearEquiv.symm y))) =
        inner Complex (C (U.toLinearEquiv.symm x)) (C (U.toLinearEquiv.symm y)) :=
      U.map_inner _ _
    _ = inner Complex (U.toLinearEquiv.symm x) (U.toLinearEquiv.symm y) :=
      hC _ _
    _ = inner Complex x y :=
      U.symm.map_inner _ _
end QEC.Coding
end
end

set_option autoImplicit false
noncomputable section
open QEC QEC.Coding
open scoped BigOperators
namespace QEC.Coding
theorem _root_.solution (C : Semantics.Operator Why24QuditSpace) :
    Why24IsUnitary (why24QuditQubitUnitary.conjOperator C) ↔ Why24IsUnitary C := by
  constructor
  · intro hC
    have hback := why24IsUnitary_conjOperator why24QuditQubitUnitary.symm hC
    simpa using hback
  · exact why24IsUnitary_conjOperator why24QuditQubitUnitary
end QEC.Coding
