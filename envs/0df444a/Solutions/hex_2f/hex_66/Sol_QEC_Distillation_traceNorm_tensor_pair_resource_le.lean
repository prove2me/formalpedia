-- Prove2me | solution 1 for QEC.Distillation.traceNorm_tensor_pair_resource_le
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:34:13.129667+00:00
-- url     : https://prove2.me/submissions/4732d3cb-5d17-41db-b0ae-dc50f70f2c51

import Theorems.hex_4f.hex_a5.Thm_QEC_Semantics_traceNorm_add_le
import Theorems.hex_69.hex_52.Thm_QEC_Semantics_QuantumChannel_traceNorm_apply_le_of_isSymmetric
import Theorems.hex_f9.hex_c9.Thm_QEC_Semantics_ThermalEncoding_prepareRight_apply
import Theorems.hex_ac.hex_31.Thm_QEC_Distillation_traceNorm_tensor_right_resource_le
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Definitions.hex_4e.hex_e4.Def_QEC_Distillation_FiveQubitT_Recurrence
import Definitions.hex_5b.hex_56.Def_QEC_Distillation_FifteenQubitH_Threshold
import Definitions.hex_e9.hex_e0.Def_QEC_Distillation_Universality_FiniteRegisterUniversality
import Definitions.hex_b8.hex_51.Def_QEC_Distillation_Universality_GeneratedUniversality
import Definitions.hex_d1.hex_62.Def_QEC_Distillation_Universality_IdealResourceUniversality
import Definitions.hex_ed.hex_ad.Def_QEC_Semantics_Core_OperatorTraceNorm
import Definitions.hex_6f.hex_86.Def_QEC_Semantics_Entropy_MatrixRelative
import Definitions.hex_56.hex_22.Def_QEC_Semantics_Channels_TraceNorm
import Definitions.hex_40.hex_45.Def_QEC_Semantics_Channels_ChoiKraus
import Definitions.hex_92.hex_50.Def_QEC_Semantics_Dynamics_ThermalEncoding
import Definitions.hex_d3.hex_77.Def_QEC_Distillation_MagicStateThreshold_Universality
set_option autoImplicit false
noncomputable section
universe u v
open QEC
open QEC.Distillation
open Semantics Semantics.Qubit
open Coding.PauliSymplectic
open OneQubitMagic
open GeneratedUniversality
open FiniteRegisterUniversality
open FiniteRegisterUniversality.FiniteRegisterCircuit
open scoped BigOperators Matrix.Norms.Elementwise
open AdaptiveIdealClifford PhaseInjection

/- Adapted from QudeLeap/Lean-QECert (Apache-2.0), commit 4a64933303628b4f94c4567347e86636853f64a4, QEC/Distillation/MagicStateThreshold/Universality.lean. Changes: platform dependency imports, fresh private helper names, and top-level solution name. -/
private theorem rt_traceNorm_tensor_left_resource_le
    (resource ideal data : DensityOperator QubitSpace) :
    traceNorm
      (TensorProduct.map resource.toOperator data.toOperator -
        TensorProduct.map ideal.toOperator data.toOperator) ≤
      traceNorm (resource.toOperator - ideal.toOperator) := by
  let Phi : QuantumChannel QubitSpace (CompositeSystem QubitSpace QubitSpace) :=
    ThermalEncoding.prepareRight QubitSpace QubitSpace data
  have hPhi (sigma : DensityOperator QubitSpace) :
      Phi sigma.toOperator = TensorProduct.map sigma.toOperator data.toOperator := by
    exact ThermalEncoding.prepareRight_apply QubitSpace QubitSpace data sigma.toOperator
  have hsym : (resource.toOperator - ideal.toOperator).IsSymmetric :=
    resource.positive.isSymmetric.sub ideal.positive.isSymmetric
  calc
    traceNorm
        (TensorProduct.map resource.toOperator data.toOperator -
          TensorProduct.map ideal.toOperator data.toOperator) =
        traceNorm (Phi (resource.toOperator - ideal.toOperator)) := by
          rw [map_sub, hPhi resource, hPhi ideal]
    _ ≤ traceNorm (resource.toOperator - ideal.toOperator) :=
      Phi.traceNorm_apply_le_of_isSymmetric _ hsym

theorem solution
    (resource ideal : DensityOperator QubitSpace) :
    traceNorm
      (TensorProduct.map resource.toOperator resource.toOperator -
        TensorProduct.map ideal.toOperator ideal.toOperator) ≤
      2 * traceNorm (resource.toOperator - ideal.toOperator) := by
  calc
    traceNorm
        (TensorProduct.map resource.toOperator resource.toOperator -
          TensorProduct.map ideal.toOperator ideal.toOperator) =
        traceNorm
          ((TensorProduct.map resource.toOperator resource.toOperator -
            TensorProduct.map ideal.toOperator resource.toOperator) +
            (TensorProduct.map ideal.toOperator resource.toOperator -
              TensorProduct.map ideal.toOperator ideal.toOperator)) := by
          congr 1
          abel
    _ ≤ traceNorm
          (TensorProduct.map resource.toOperator resource.toOperator -
            TensorProduct.map ideal.toOperator resource.toOperator) +
        traceNorm
          (TensorProduct.map ideal.toOperator resource.toOperator -
            TensorProduct.map ideal.toOperator ideal.toOperator) :=
      traceNorm_add_le _ _
    _ ≤ traceNorm (resource.toOperator - ideal.toOperator) +
        traceNorm (resource.toOperator - ideal.toOperator) := by
      apply add_le_add
      · exact rt_traceNorm_tensor_left_resource_le resource ideal resource
      · exact traceNorm_tensor_right_resource_le ideal resource ideal
    _ = 2 * traceNorm (resource.toOperator - ideal.toOperator) := by ring
