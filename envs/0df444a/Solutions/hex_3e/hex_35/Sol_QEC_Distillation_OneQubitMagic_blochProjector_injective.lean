-- Prove2me | solution 1 for QEC.Distillation.OneQubitMagic.blochProjector_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-10T12:10:25.211011+00:00
-- url     : https://prove2.me/submissions/fd6d8547-7a40-4d5d-a5a4-12353d318ce5

import Definitions.hex_fa.hex_4b.Def_QEC_Distillation_Universality_OneQubitClifford
import Definitions.hex_a9.hex_c5.Def_QEC_Distillation_Universality_OneQubitMagicState
import Theorems.hex_c6.hex_44.Thm_QEC_Distillation_OneQubitMagic_trace_pauli_mul_blochProjector
import Theorems.hex_7a.hex_6d.Thm_QEC_Distillation_OneQubitMagic_hadamard_conj_one
import Theorems.hex_bd.hex_69.Thm_QEC_Distillation_OneQubitMagic_phase_conj_one
import Theorems.hex_55.hex_bb.Thm_QEC_Semantics_Qubit_localXSupport_apply
import Theorems.hex_b3.hex_00.Thm_QEC_Semantics_Qubit_localZSupport_apply
import Theorems.hex_4d.hex_5b.Thm_QEC_Semantics_UnitaryTransport_conjDensity_apply
import Theorems.hex_8a.hex_12.Thm_QEC_Semantics_UnitaryTransport_conjDensity_toOperator
attribute [local simp] QEC.Distillation.OneQubitMagic.hadamard_conj_one
attribute [local simp] QEC.Distillation.OneQubitMagic.phase_conj_one
attribute [local simp] QEC.Semantics.Qubit.localXSupport_apply
attribute [local simp] QEC.Semantics.Qubit.localZSupport_apply
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_apply
attribute [local simp] QEC.Semantics.UnitaryTransport.conjDensity_toOperator



set_option autoImplicit false
noncomputable section
open QEC
open QEC.Distillation
open QEC.Distillation.OneQubitMagic
open Semantics Semantics.Qubit
namespace QEC.Distillation.OneQubitMagic
theorem _root_.solution : Function.Injective blochProjector := by
  intro r s hrs
  funext i
  apply Complex.ofReal_injective
  simpa only [trace_pauli_mul_blochProjector] using congrArg
    (fun projector =>
      LinearMap.trace Complex QubitSpace (pauliOperator i * projector)) hrs
end QEC.Distillation.OneQubitMagic
