-- Prove2me | solution 1 for QEC.Distillation.tActualRawTree_aggregate_traceNorm_le
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:25:27.739154+00:00
-- url     : https://prove2.me/submissions/4e1037e3-e103-4396-ab8d-0dd7d91f8830

import Mathlib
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
import Theorems.hex_fe.hex_95.Thm_QEC_Semantics_FiniteInstrument_sum_branchOperator_eq_inducedMap
import Theorems.hex_69.hex_52.Thm_QEC_Semantics_QuantumChannel_traceNorm_apply_le_of_isSymmetric
import Theorems.hex_f7.hex_55.Thm_QEC_Semantics_ThermalEncoding_tensorMap_positive
import Theorems.hex_6d.hex_1b.Thm_QEC_Semantics_partialTraceRightRaw_trace_preserving
import Theorems.hex_6c.hex_10.Thm_QEC_Semantics_positivePart_positive
import Theorems.hex_f8.hex_16.Thm_QEC_Semantics_negativePart_positive
import Theorems.hex_39.hex_6a.Thm_QEC_Semantics_positivePart_sub_negativePart
import Theorems.hex_31.hex_1c.Thm_QEC_Semantics_traceNorm_eq_re_trace_of_positive
import Theorems.hex_f6.hex_2a.Thm_QEC_Semantics_traceNorm_eq_sum_parts
import Theorems.hex_59.hex_9b.Thm_QEC_Semantics_traceNorm_eq_zero_iff
import Theorems.hex_4f.hex_a5.Thm_QEC_Semantics_traceNorm_add_le
import Theorems.hex_2c.hex_4a.Thm_QEC_Semantics_traceNorm_neg
import Theorems.hex_b7.hex_2b.Thm_QEC_Semantics_traceNorm_nonneg
import Theorems.hex_2f.hex_66.Thm_QEC_Distillation_traceNorm_tensor_pair_resource_le
import Theorems.hex_2c.hex_95.Thm_QEC_Distillation_tRejectedDataRaw_discardsFullPair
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

-- Adapted from https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Distillation/MagicStateThreshold/Universality.lean#L4984-L5003
namespace QEC.Distillation.AggregateProof

-- Universality.lean, lines 931–959
private theorem retrySyndrome_univ :
    (Finset.univ : Finset (JointSyndrome (Fin 1))) =
      {observedRetrySyndrome true, observedRetrySyndrome false} := by
  ext syndrome
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton]
  have hcases : syndrome = observedRetrySyndrome true ∨
      syndrome = observedRetrySyndrome false := by
    cases h : syndrome 0 with
    | positive =>
        left
        funext i
        fin_cases i
        simpa [observedRetrySyndrome, observedRetryOutcome, h]
    | negative =>
        right
        funext i
        fin_cases i
        simpa [observedRetrySyndrome, observedRetryOutcome, h]
  constructor
  · intro _
    exact hcases
  · intro _
    trivial

private theorem observedRetrySyndromes_ne :
    observedRetrySyndrome true ≠ observedRetrySyndrome false := by
  intro h
  have hzero := congrFun h 0
  simp [observedRetrySyndrome, observedRetryOutcome] at hzero

-- Universality.lean, lines 963–997
private theorem phaseBranchRaw_trace_sum
    (resource data : Operator QubitSpace) :
    LinearMap.trace Complex QubitSpace (phaseBranchRaw resource data true) +
      LinearMap.trace Complex QubitSpace (phaseBranchRaw resource data false) =
      LinearMap.trace Complex QubitSpace data *
        LinearMap.trace Complex QubitSpace resource := by
  let input := injectedInputRaw data resource
  have hbranches :
      zzMeasurement.instrument.branchOperator (observedRetrySyndrome true) input +
        zzMeasurement.instrument.branchOperator (observedRetrySyndrome false) input =
          zzMeasurement.instrument.kraus.inducedMap input := by
    have hnotmem : observedRetrySyndrome true ∉
        ({observedRetrySyndrome false} : Finset (JointSyndrome (Fin 1))) := by
      intro hmem
      exact observedRetrySyndromes_ne (by simpa using hmem)
    rw [← zzMeasurement.instrument.sum_branchOperator_eq_inducedMap, retrySyndrome_univ,
      Finset.sum_insert hnotmem, Finset.sum_singleton]
  calc
    LinearMap.trace Complex QubitSpace (phaseBranchRaw resource data true) +
        LinearMap.trace Complex QubitSpace (phaseBranchRaw resource data false) =
        LinearMap.trace Complex TwoQubit.TwoQubitSpace
          (zzMeasurement.instrument.branchOperator (observedRetrySyndrome true) input) +
          LinearMap.trace Complex TwoQubit.TwoQubitSpace
            (zzMeasurement.instrument.branchOperator (observedRetrySyndrome false) input) := by
          simp [phaseBranchRaw, input, oneShotPostprocess.trace_map]
    _ = LinearMap.trace Complex TwoQubit.TwoQubitSpace
          (zzMeasurement.instrument.kraus.inducedMap input) := by
          rw [← map_add, hbranches]
    _ = LinearMap.trace Complex TwoQubit.TwoQubitSpace input := by
          exact zzMeasurement.instrument.kraus.inducedMap_trace_preserving
            (jointStabilizerKrausFamily_complete zzMeasurement.checks zzMeasurement.commute) input
    _ = LinearMap.trace Complex QubitSpace data *
        LinearMap.trace Complex QubitSpace resource := by
          simp [input, injectedInputRaw, UnitaryTransport.trace_conjOperator,
            LinearMap.trace_tensorProduct']

-- Universality.lean, lines 1031–1045
private theorem injectedInputRaw_positive (data resource : Operator QubitSpace)
    (hdata : LinearMap.IsPositive data) (hresource : LinearMap.IsPositive resource) :
    LinearMap.IsPositive (injectedInputRaw data resource) := by
  unfold injectedInputRaw
  apply TwoQubit.tensorRegisterTransport.isPositive_conjOperator
  exact ThermalEncoding.tensorMap_positive data resource hdata hresource

private theorem phaseBranchRaw_positive (resource data : Operator QubitSpace)
    (hresource : LinearMap.IsPositive resource) (hdata : LinearMap.IsPositive data)
    (coin : Bool) :
    LinearMap.IsPositive (phaseBranchRaw resource data coin) := by
  unfold phaseBranchRaw
  apply oneShotPostprocess.map_positive
  apply zzMeasurement.instrument.branchOperator_positive
  exact injectedInputRaw_positive data resource hdata hresource

-- Universality.lean, lines 1057–1085
private theorem tPairInputRaw_positive (t : DensityOperator QubitSpace) :
    LinearMap.IsPositive (tPairInputRaw t) := by
  unfold tPairInputRaw
  apply TwoQubit.tensorRegisterTransport.isPositive_conjOperator
  exact ThermalEncoding.tensorMap_positive t.toOperator t.toOperator t.positive t.positive

private theorem tPairBranchRaw_positive (t : DensityOperator QubitSpace) (coin : Bool) :
    LinearMap.IsPositive (tPairBranchRaw t coin) := by
  unfold tPairBranchRaw
  apply zzMeasurement.instrument.branchOperator_positive
  exact tPairInputRaw_positive t

private theorem tAcceptedPhaseRaw_positive (t : DensityOperator QubitSpace) :
    LinearMap.IsPositive (tAcceptedPhaseRaw t) := by
  unfold tAcceptedPhaseRaw
  apply (QuantumChannel.unitaryConj hadamardTransport).map_positive
  apply oneShotPostprocess.map_positive
  exact tPairBranchRaw_positive t true

private theorem tRejectedDataRaw_positive (data : Operator QubitSpace)
    (t : DensityOperator QubitSpace) (hdata : LinearMap.IsPositive data) :
    LinearMap.IsPositive (tRejectedDataRaw data t) := by
  unfold tRejectedDataRaw
  change LinearMap.IsPositive
    ((partialTraceRightRaw_cptp QubitSpace TwoQubit.TwoQubitSpace).toLinearMap
      (TensorProduct.map data (tPairBranchRaw t false)))
  apply (partialTraceRightRaw_cptp QubitSpace TwoQubit.TwoQubitSpace).map_positive
  exact ThermalEncoding.tensorMap_positive data (tPairBranchRaw t false) hdata
    (tPairBranchRaw_positive t false)

-- Universality.lean, lines 1456–1503
private theorem tPairBranchRaw_trace_sum (t : DensityOperator QubitSpace) :
    LinearMap.trace Complex TwoQubit.TwoQubitSpace (tPairBranchRaw t true) +
        LinearMap.trace Complex TwoQubit.TwoQubitSpace (tPairBranchRaw t false) = 1 := by
  let input := tPairInputRaw t
  have hbranches :
      zzMeasurement.instrument.branchOperator (observedRetrySyndrome true) input +
        zzMeasurement.instrument.branchOperator (observedRetrySyndrome false) input =
          zzMeasurement.instrument.kraus.inducedMap input := by
    have hnotmem : observedRetrySyndrome true ∉
        ({observedRetrySyndrome false} : Finset (JointSyndrome (Fin 1))) := by
      intro hmem
      exact observedRetrySyndromes_ne (by simpa using hmem)
    rw [← zzMeasurement.instrument.sum_branchOperator_eq_inducedMap, retrySyndrome_univ,
      Finset.sum_insert hnotmem, Finset.sum_singleton]
  calc
    LinearMap.trace Complex TwoQubit.TwoQubitSpace (tPairBranchRaw t true) +
        LinearMap.trace Complex TwoQubit.TwoQubitSpace (tPairBranchRaw t false) =
        LinearMap.trace Complex TwoQubit.TwoQubitSpace
          (zzMeasurement.instrument.kraus.inducedMap input) := by
            rw [← map_add]
            change
              LinearMap.trace Complex TwoQubit.TwoQubitSpace
                (zzMeasurement.instrument.branchOperator (observedRetrySyndrome true) input +
                  zzMeasurement.instrument.branchOperator (observedRetrySyndrome false) input) = _
            rw [hbranches]
    _ = LinearMap.trace Complex TwoQubit.TwoQubitSpace input := by
          exact zzMeasurement.instrument.kraus.inducedMap_trace_preserving
            (jointStabilizerKrausFamily_complete zzMeasurement.checks zzMeasurement.commute) input
    _ = 1 := by
          simp [input, tPairInputRaw, UnitaryTransport.trace_conjOperator,
            LinearMap.trace_tensorProduct', t.trace_one]

private theorem tAcceptedPhaseRaw_trace (t : DensityOperator QubitSpace) :
    LinearMap.trace Complex QubitSpace (tAcceptedPhaseRaw t) =
      LinearMap.trace Complex TwoQubit.TwoQubitSpace (tPairBranchRaw t true) := by
  change
    LinearMap.trace Complex QubitSpace
        (hadamardTransport.conjOperator (oneShotPostprocess (tPairBranchRaw t true))) = _
  rw [UnitaryTransport.trace_conjOperator]
  exact oneShotPostprocess.trace_map _

private theorem tRejectedDataRaw_trace (data : Operator QubitSpace)
    (t : DensityOperator QubitSpace) :
    LinearMap.trace Complex QubitSpace (tRejectedDataRaw data t) =
      LinearMap.trace Complex QubitSpace data *
        LinearMap.trace Complex TwoQubit.TwoQubitSpace (tPairBranchRaw t false) := by
  rw [tRejectedDataRaw_discardsFullPair, map_smul]
  ring

-- Universality.lean, lines 2023–2069
private theorem injectedInputRaw_add (data₁ data₂ resource : Operator QubitSpace) :
    injectedInputRaw (data₁ + data₂) resource =
      injectedInputRaw data₁ resource + injectedInputRaw data₂ resource := by
  unfold injectedInputRaw
  rw [TensorProduct.map_add_left]
  exact TwoQubit.tensorRegisterTransport.conjOperatorLinearMap.map_add _ _

private theorem injectedInputRaw_smul (scalar : Complex) (data resource : Operator QubitSpace) :
    injectedInputRaw (scalar • data) resource =
      scalar • injectedInputRaw data resource := by
  unfold injectedInputRaw
  rw [TensorProduct.map_smul_left]
  exact TwoQubit.tensorRegisterTransport.conjOperatorLinearMap.map_smul scalar _

private noncomputable def phaseBranchRawLinear (resource : Operator QubitSpace)
    (coin : Bool) :
    Operator QubitSpace →ₗ[Complex] Operator QubitSpace where
  toFun := fun data => phaseBranchRaw resource data coin
  map_add' := by
    intro data₁ data₂
    classical
    unfold phaseBranchRaw FiniteInstrument.branchOperator
    rw [injectedInputRaw_add]
    simp only [LinearMap.comp_add, LinearMap.add_comp]
    rw [← map_add]
    congr 1
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> simp
  map_smul' := by
    intro scalar data
    classical
    unfold phaseBranchRaw FiniteInstrument.branchOperator
    rw [injectedInputRaw_smul]
    simp only [LinearMap.comp_smul, LinearMap.smul_comp]
    rw [← map_smul]
    congr 1
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> simp

private theorem phaseBranchRawLinear_apply (resource data : Operator QubitSpace)
    (coin : Bool) :
    phaseBranchRawLinear resource coin data = phaseBranchRaw resource data coin :=
  rfl

-- Universality.lean, lines 2511–2554
private theorem injectedInputRaw_add_right
    (data resource₁ resource₂ : Operator QubitSpace) :
    injectedInputRaw data (resource₁ + resource₂) =
      injectedInputRaw data resource₁ + injectedInputRaw data resource₂ := by
  unfold injectedInputRaw
  rw [TensorProduct.map_add_right]
  exact TwoQubit.tensorRegisterTransport.conjOperatorLinearMap.map_add _ _

private theorem injectedInputRaw_smul_right
    (scalar : Complex) (data resource : Operator QubitSpace) :
    injectedInputRaw data (scalar • resource) =
      scalar • injectedInputRaw data resource := by
  unfold injectedInputRaw
  rw [TensorProduct.map_smul_right]
  exact TwoQubit.tensorRegisterTransport.conjOperatorLinearMap.map_smul scalar _

private noncomputable def phaseBranchRawResourceLinear
    (data : Operator QubitSpace) (coin : Bool) :
    Operator QubitSpace →ₗ[Complex] Operator QubitSpace where
  toFun := fun resource => phaseBranchRaw resource data coin
  map_add' := by
    intro resource₁ resource₂
    classical
    unfold phaseBranchRaw FiniteInstrument.branchOperator
    rw [injectedInputRaw_add_right]
    simp only [LinearMap.comp_add, LinearMap.add_comp]
    rw [← map_add]
    congr 1
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> simp
  map_smul' := by
    intro scalar resource
    classical
    unfold phaseBranchRaw FiniteInstrument.branchOperator
    rw [injectedInputRaw_smul_right]
    simp only [LinearMap.comp_smul, LinearMap.smul_comp]
    rw [← map_smul]
    congr 1
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> simp

-- Universality.lean, lines 3271–3273
private theorem rawAggregate_append (left right : List BK05RawLeaf) :
    rawAggregate (left ++ right) = rawAggregate left + rawAggregate right := by
  simp [rawAggregate]

-- Universality.lean, lines 3364–3389
private noncomputable def observedBranchLinear (coin : Bool) :
    Operator TwoQubit.TwoQubitSpace →ₗ[Complex] Operator TwoQubit.TwoQubitSpace where
  toFun := fun input =>
    zzMeasurement.instrument.branchOperator (observedRetrySyndrome coin) input
  map_add' := by
    intro input₁ input₂
    classical
    unfold FiniteInstrument.branchOperator
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> simp [LinearMap.comp_add, LinearMap.add_comp]
  map_smul' := by
    intro scalar input
    classical
    unfold FiniteInstrument.branchOperator
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> simp [LinearMap.comp_smul, LinearMap.smul_comp]

private theorem observedBranchLinear_apply (coin : Bool)
    (input : Operator TwoQubit.TwoQubitSpace) :
    observedBranchLinear coin input =
      zzMeasurement.instrument.branchOperator (observedRetrySyndrome coin) input :=
  rfl

-- Universality.lean, lines 3409–3445
private theorem observedBranchPostprocess_trace_sum
    (input : Operator TwoQubit.TwoQubitSpace) :
    LinearMap.trace Complex QubitSpace
        (oneShotPostprocess
          (zzMeasurement.instrument.branchOperator (observedRetrySyndrome true) input)) +
      LinearMap.trace Complex QubitSpace
        (oneShotPostprocess
          (zzMeasurement.instrument.branchOperator (observedRetrySyndrome false) input)) =
        LinearMap.trace Complex TwoQubit.TwoQubitSpace input := by
  have hbranches :
      zzMeasurement.instrument.branchOperator (observedRetrySyndrome true) input +
        zzMeasurement.instrument.branchOperator (observedRetrySyndrome false) input =
          zzMeasurement.instrument.kraus.inducedMap input := by
    have hnotmem : observedRetrySyndrome true ∉
        ({observedRetrySyndrome false} : Finset (JointSyndrome (Fin 1))) := by
      intro hmem
      exact observedRetrySyndromes_ne (by simpa using hmem)
    rw [← zzMeasurement.instrument.sum_branchOperator_eq_inducedMap, retrySyndrome_univ,
      Finset.sum_insert hnotmem, Finset.sum_singleton]
  calc
    LinearMap.trace Complex QubitSpace
        (oneShotPostprocess
          (zzMeasurement.instrument.branchOperator (observedRetrySyndrome true) input)) +
      LinearMap.trace Complex QubitSpace
        (oneShotPostprocess
          (zzMeasurement.instrument.branchOperator (observedRetrySyndrome false) input)) =
        LinearMap.trace Complex TwoQubit.TwoQubitSpace
          (zzMeasurement.instrument.branchOperator (observedRetrySyndrome true) input) +
          LinearMap.trace Complex TwoQubit.TwoQubitSpace
            (zzMeasurement.instrument.branchOperator (observedRetrySyndrome false) input) := by
          simp [oneShotPostprocess.trace_map]
    _ = LinearMap.trace Complex TwoQubit.TwoQubitSpace
          (zzMeasurement.instrument.kraus.inducedMap input) := by
          rw [← map_add, hbranches]
    _ = LinearMap.trace Complex TwoQubit.TwoQubitSpace input := by
          exact zzMeasurement.instrument.kraus.inducedMap_trace_preserving
            (jointStabilizerKrausFamily_complete zzMeasurement.checks zzMeasurement.commute) input

-- Universality.lean, lines 3937–5003
private noncomputable def tPairRejectedDataLinear (data : Operator QubitSpace) :
    Operator TwoQubit.TwoQubitSpace →ₗ[Complex] Operator QubitSpace where
  toFun := fun pair =>
    partialTraceRightRaw QubitSpace TwoQubit.TwoQubitSpace
      (TensorProduct.map data pair)
  map_add' := by
    intro pair₁ pair₂
    change (partialTraceRightRaw_cptp QubitSpace TwoQubit.TwoQubitSpace).toLinearMap
        (TensorProduct.map data (pair₁ + pair₂)) = _
    rw [TensorProduct.map_add_right]
    exact (partialTraceRightRaw_cptp QubitSpace TwoQubit.TwoQubitSpace).toLinearMap.map_add _ _
  map_smul' := by
    intro scalar pair
    change (partialTraceRightRaw_cptp QubitSpace TwoQubit.TwoQubitSpace).toLinearMap
        (TensorProduct.map data (scalar • pair)) = _
    rw [TensorProduct.map_smul_right]
    exact (partialTraceRightRaw_cptp QubitSpace TwoQubit.TwoQubitSpace).toLinearMap.map_smul _ _

private theorem tPairRejectedDataLinear_apply (data : Operator QubitSpace)
    (pair : Operator TwoQubit.TwoQubitSpace) :
    tPairRejectedDataLinear data pair =
      partialTraceRightRaw QubitSpace TwoQubit.TwoQubitSpace
        (TensorProduct.map data pair) :=
  rfl

/-- The accepted source-pair branch, including its actual postprocess and
Hadamard frame, packaged linearly in the raw pair input. -/
private noncomputable def tPairAcceptedPhaseLinear :
    Operator TwoQubit.TwoQubitSpace →ₗ[Complex] Operator QubitSpace :=
  (QuantumChannel.unitaryConj hadamardTransport).toLinearMap.comp
    (oneShotPostprocess.toLinearMap.comp (observedBranchLinear true))

private theorem tPairAcceptedPhaseLinear_apply
    (pair : Operator TwoQubit.TwoQubitSpace) :
    tPairAcceptedPhaseLinear pair =
      (QuantumChannel.unitaryConj hadamardTransport)
        (oneShotPostprocess
          (zzMeasurement.instrument.branchOperator (observedRetrySyndrome true) pair)) :=
  rfl

/-- A single physical source-pair attempt followed by its two phase
continuations and its full-pair rejection continuation. -/
private noncomputable def tPairContinuationLinear
    (data : Operator QubitSpace)
    (nextTrue nextFalse onReject : Operator QubitSpace →ₗ[Complex] Operator QubitSpace) :
    Operator TwoQubit.TwoQubitSpace →ₗ[Complex] Operator QubitSpace :=
  nextTrue.comp ((phaseBranchRawResourceLinear data true).comp tPairAcceptedPhaseLinear) +
    nextFalse.comp ((phaseBranchRawResourceLinear data false).comp tPairAcceptedPhaseLinear) +
    onReject.comp ((tPairRejectedDataLinear data).comp (observedBranchLinear false))

private theorem tPairContinuationLinear_apply
    (data : Operator QubitSpace)
    (nextTrue nextFalse onReject : Operator QubitSpace →ₗ[Complex] Operator QubitSpace)
    (pair : Operator TwoQubit.TwoQubitSpace) :
    tPairContinuationLinear data nextTrue nextFalse onReject pair =
      nextTrue (phaseBranchRaw
        ((QuantumChannel.unitaryConj hadamardTransport)
          (oneShotPostprocess
            (zzMeasurement.instrument.branchOperator (observedRetrySyndrome true) pair)))
        data true) +
      nextFalse (phaseBranchRaw
        ((QuantumChannel.unitaryConj hadamardTransport)
          (oneShotPostprocess
            (zzMeasurement.instrument.branchOperator (observedRetrySyndrome true) pair)))
        data false) +
      onReject (partialTraceRightRaw QubitSpace TwoQubit.TwoQubitSpace
        (TensorProduct.map data
          (zzMeasurement.instrument.branchOperator (observedRetrySyndrome false) pair))) := by
  change nextTrue (phaseBranchRaw (tPairAcceptedPhaseLinear pair) data true) +
      nextFalse (phaseBranchRaw (tPairAcceptedPhaseLinear pair) data false) +
      onReject (tPairRejectedDataLinear data (observedBranchLinear false pair)) = _
  rw [tPairAcceptedPhaseLinear_apply, observedBranchLinear_apply,
    tPairRejectedDataLinear_apply]

/-- The literal rejection-and-discard map is linear in the accumulated raw
data when the source pair is fixed. -/
private noncomputable def tRejectedDataRawLinear (t : DensityOperator QubitSpace) :
    Operator QubitSpace →ₗ[Complex] Operator QubitSpace where
  toFun := fun data => tRejectedDataRaw data t
  map_add' := by
    intro data₁ data₂
    change (partialTraceRightRaw_cptp QubitSpace TwoQubit.TwoQubitSpace).toLinearMap
        (TensorProduct.map (data₁ + data₂) (tPairBranchRaw t false)) = _
    rw [TensorProduct.map_add_left]
    exact (partialTraceRightRaw_cptp QubitSpace TwoQubit.TwoQubitSpace).toLinearMap.map_add _ _
  map_smul' := by
    intro scalar data
    change (partialTraceRightRaw_cptp QubitSpace TwoQubit.TwoQubitSpace).toLinearMap
        (TensorProduct.map (scalar • data) (tPairBranchRaw t false)) = _
    rw [TensorProduct.map_smul_left]
    exact (partialTraceRightRaw_cptp QubitSpace TwoQubit.TwoQubitSpace).toLinearMap.map_smul _ _

private theorem tRejectedDataRawLinear_apply (t : DensityOperator QubitSpace)
    (data : Operator QubitSpace) :
    tRejectedDataRawLinear t data = tRejectedDataRaw data t :=
  rfl

/-- The aggregate of one literal bounded fresh-T-pair supplier, linear in
the accumulated raw data.  Its accepted branches use the actual unnormalised
phase resource and every rejection recurses only after complete-pair discard. -/
private noncomputable def tSupplyAggregateLinear
    (t : DensityOperator QubitSpace) : Nat →
      (Operator QubitSpace →ₗ[Complex] Operator QubitSpace) →
      (Operator QubitSpace →ₗ[Complex] Operator QubitSpace) →
      Operator QubitSpace →ₗ[Complex] Operator QubitSpace
  | 0, _, _ => LinearMap.id
  | attempts + 1, nextTrue, nextFalse =>
      nextTrue.comp (phaseBranchRawLinear (tAcceptedPhaseRaw t) true) +
        nextFalse.comp (phaseBranchRawLinear (tAcceptedPhaseRaw t) false) +
        (tSupplyAggregateLinear t attempts nextTrue nextFalse).comp
          (tRejectedDataRawLinear t)

/-- The aggregate of the complete literal T retry tree, retaining target,
phase-exhausted, and supplier-exhausted leaves. -/
private noncomputable def tRetryAggregateLinear
    (t : DensityOperator QubitSpace) (pairAttempts : Nat) (target : ZMod 12) :
    Nat → ZMod 12 → Operator QubitSpace →ₗ[Complex] Operator QubitSpace
  | 0, _ => LinearMap.id
  | remaining + 1, position =>
      if position = target then LinearMap.id else
        tSupplyAggregateLinear t pairAttempts
          (tRetryAggregateLinear t pairAttempts target remaining (position + 1))
          (tRetryAggregateLinear t pairAttempts target remaining (position - 1))

private theorem tPairAcceptedPhaseLinear_positive
    (pair : Operator TwoQubit.TwoQubitSpace) (hpair : LinearMap.IsPositive pair) :
    LinearMap.IsPositive (tPairAcceptedPhaseLinear pair) := by
  rw [tPairAcceptedPhaseLinear_apply]
  apply (QuantumChannel.unitaryConj hadamardTransport).map_positive
  apply oneShotPostprocess.map_positive
  exact zzMeasurement.instrument.branchOperator_positive _ hpair

private theorem tPairRejectedDataLinear_positive
    (data : Operator QubitSpace) (pair : Operator TwoQubit.TwoQubitSpace)
    (hdata : LinearMap.IsPositive data) (hpair : LinearMap.IsPositive pair) :
    LinearMap.IsPositive (tPairRejectedDataLinear data pair) := by
  rw [tPairRejectedDataLinear_apply]
  change LinearMap.IsPositive
    ((partialTraceRightRaw_cptp QubitSpace TwoQubit.TwoQubitSpace).toLinearMap
      (TensorProduct.map data pair))
  apply (partialTraceRightRaw_cptp QubitSpace TwoQubit.TwoQubitSpace).map_positive
  exact ThermalEncoding.tensorMap_positive data pair hdata hpair

private theorem tPairAcceptedPhaseLinear_trace
    (pair : Operator TwoQubit.TwoQubitSpace) :
    LinearMap.trace Complex QubitSpace (tPairAcceptedPhaseLinear pair) =
      LinearMap.trace Complex TwoQubit.TwoQubitSpace
        (zzMeasurement.instrument.branchOperator (observedRetrySyndrome true) pair) := by
  rw [tPairAcceptedPhaseLinear_apply]
  calc
    LinearMap.trace Complex QubitSpace
        ((QuantumChannel.unitaryConj hadamardTransport)
          (oneShotPostprocess
            (zzMeasurement.instrument.branchOperator (observedRetrySyndrome true) pair))) =
        LinearMap.trace Complex QubitSpace
          (oneShotPostprocess
            (zzMeasurement.instrument.branchOperator (observedRetrySyndrome true) pair)) :=
      (QuantumChannel.unitaryConj hadamardTransport).trace_map _
    _ = _ := oneShotPostprocess.trace_map _

private theorem tPairRejectedDataLinear_trace
    (data : Operator QubitSpace) (pair : Operator TwoQubit.TwoQubitSpace) :
    LinearMap.trace Complex QubitSpace (tPairRejectedDataLinear data pair) =
      LinearMap.trace Complex QubitSpace data *
        LinearMap.trace Complex TwoQubit.TwoQubitSpace pair := by
  rw [tPairRejectedDataLinear_apply,
    partialTraceRightRaw_trace_preserving QubitSpace TwoQubit.TwoQubitSpace]
  exact LinearMap.trace_tensorProduct' data pair

private theorem observedBranch_trace_sum
    (pair : Operator TwoQubit.TwoQubitSpace) :
    LinearMap.trace Complex TwoQubit.TwoQubitSpace (observedBranchLinear true pair) +
      LinearMap.trace Complex TwoQubit.TwoQubitSpace (observedBranchLinear false pair) =
      LinearMap.trace Complex TwoQubit.TwoQubitSpace pair := by
  rw [observedBranchLinear_apply, observedBranchLinear_apply]
  calc
    LinearMap.trace Complex TwoQubit.TwoQubitSpace
        (zzMeasurement.instrument.branchOperator (observedRetrySyndrome true) pair) +
      LinearMap.trace Complex TwoQubit.TwoQubitSpace
        (zzMeasurement.instrument.branchOperator (observedRetrySyndrome false) pair) =
        LinearMap.trace Complex QubitSpace
          (oneShotPostprocess
            (zzMeasurement.instrument.branchOperator (observedRetrySyndrome true) pair)) +
          LinearMap.trace Complex QubitSpace
            (oneShotPostprocess
              (zzMeasurement.instrument.branchOperator (observedRetrySyndrome false) pair)) := by
            simp [oneShotPostprocess.trace_map]
    _ = LinearMap.trace Complex TwoQubit.TwoQubitSpace pair :=
      observedBranchPostprocess_trace_sum pair

private theorem tPairContinuationLinear_positive
    (data : Operator QubitSpace)
    (nextTrue nextFalse onReject : Operator QubitSpace →ₗ[Complex] Operator QubitSpace)
    (htrue : ∀ raw, LinearMap.IsPositive raw → LinearMap.IsPositive (nextTrue raw))
    (hfalse : ∀ raw, LinearMap.IsPositive raw → LinearMap.IsPositive (nextFalse raw))
    (hreject : ∀ raw, LinearMap.IsPositive raw → LinearMap.IsPositive (onReject raw))
    (pair : Operator TwoQubit.TwoQubitSpace) (hdata : LinearMap.IsPositive data)
    (hpair : LinearMap.IsPositive pair) :
    LinearMap.IsPositive (tPairContinuationLinear data nextTrue nextFalse onReject pair) := by
  rw [tPairContinuationLinear_apply]
  apply LinearMap.IsPositive.add
  · apply LinearMap.IsPositive.add
    · apply htrue
      exact phaseBranchRaw_positive (tPairAcceptedPhaseLinear pair) data
        (tPairAcceptedPhaseLinear_positive pair hpair) hdata true
    · apply hfalse
      exact phaseBranchRaw_positive (tPairAcceptedPhaseLinear pair) data
        (tPairAcceptedPhaseLinear_positive pair hpair) hdata false
  · apply hreject
    exact tPairRejectedDataLinear_positive data (observedBranchLinear false pair) hdata
      (zzMeasurement.instrument.branchOperator_positive _ hpair)

private theorem tPairContinuationLinear_trace
    (data : Operator QubitSpace)
    (nextTrue nextFalse onReject : Operator QubitSpace →ₗ[Complex] Operator QubitSpace)
    (htrue : ∀ raw,
      LinearMap.trace Complex QubitSpace (nextTrue raw) = LinearMap.trace Complex QubitSpace raw)
    (hfalse : ∀ raw,
      LinearMap.trace Complex QubitSpace (nextFalse raw) = LinearMap.trace Complex QubitSpace raw)
    (hreject : ∀ raw,
      LinearMap.trace Complex QubitSpace (onReject raw) = LinearMap.trace Complex QubitSpace raw)
    (pair : Operator TwoQubit.TwoQubitSpace) :
    LinearMap.trace Complex QubitSpace
      (tPairContinuationLinear data nextTrue nextFalse onReject pair) =
      LinearMap.trace Complex QubitSpace data *
        LinearMap.trace Complex TwoQubit.TwoQubitSpace pair := by
  have haccepted :
      LinearMap.trace Complex QubitSpace
          ((QuantumChannel.unitaryConj hadamardTransport)
            (oneShotPostprocess
              (zzMeasurement.instrument.branchOperator (observedRetrySyndrome true) pair))) =
        LinearMap.trace Complex TwoQubit.TwoQubitSpace
          (zzMeasurement.instrument.branchOperator (observedRetrySyndrome true) pair) := by
    simpa [tPairAcceptedPhaseLinear_apply] using tPairAcceptedPhaseLinear_trace pair
  have hrejectData :
      LinearMap.trace Complex QubitSpace
          (partialTraceRightRaw QubitSpace TwoQubit.TwoQubitSpace
            (TensorProduct.map data
              (zzMeasurement.instrument.branchOperator (observedRetrySyndrome false) pair))) =
        LinearMap.trace Complex QubitSpace data *
          LinearMap.trace Complex TwoQubit.TwoQubitSpace
            (zzMeasurement.instrument.branchOperator (observedRetrySyndrome false) pair) := by
    have hreject := tPairRejectedDataLinear_trace data (observedBranchLinear false pair)
    rw [observedBranchLinear_apply] at hreject
    exact hreject
  have hbranches := observedBranch_trace_sum pair
  simp only [observedBranchLinear_apply] at hbranches
  rw [tPairContinuationLinear_apply, map_add, map_add, htrue, hfalse, hreject,
    phaseBranchRaw_trace_sum, haccepted, hrejectData, ← mul_add, hbranches]

private theorem tPairContinuationLinear_tPairInput_apply
    (t : DensityOperator QubitSpace) (data : Operator QubitSpace)
    (nextTrue nextFalse onReject : Operator QubitSpace →ₗ[Complex] Operator QubitSpace) :
    tPairContinuationLinear data nextTrue nextFalse onReject (tPairInputRaw t) =
      nextTrue (phaseBranchRaw (tAcceptedPhaseRaw t) data true) +
        nextFalse (phaseBranchRaw (tAcceptedPhaseRaw t) data false) +
        onReject (tRejectedDataRaw data t) := by
  simp only [tPairContinuationLinear_apply, tAcceptedPhaseRaw, tRejectedDataRaw, tPairBranchRaw]

/-- After both accepted phase outcomes and the full-pair rejection are
retained, a source-pair continuation contracts a self-adjoint pair difference
by the real trace of its raw data input. -/
private theorem tPairContinuationLinear_traceNorm_le
    (data : Operator QubitSpace)
    (nextTrue nextFalse onReject : Operator QubitSpace →ₗ[Complex] Operator QubitSpace)
    (htruePositive : ∀ raw, LinearMap.IsPositive raw → LinearMap.IsPositive (nextTrue raw))
    (hfalsePositive : ∀ raw, LinearMap.IsPositive raw → LinearMap.IsPositive (nextFalse raw))
    (hrejectPositive : ∀ raw, LinearMap.IsPositive raw → LinearMap.IsPositive (onReject raw))
    (htrueTrace : ∀ raw,
      LinearMap.trace Complex QubitSpace (nextTrue raw) = LinearMap.trace Complex QubitSpace raw)
    (hfalseTrace : ∀ raw,
      LinearMap.trace Complex QubitSpace (nextFalse raw) = LinearMap.trace Complex QubitSpace raw)
    (hrejectTrace : ∀ raw,
      LinearMap.trace Complex QubitSpace (onReject raw) = LinearMap.trace Complex QubitSpace raw)
    (input : Operator TwoQubit.TwoQubitSpace) (hdata : LinearMap.IsPositive data)
    (hinput : input.IsSymmetric) :
    traceNorm (tPairContinuationLinear data nextTrue nextFalse onReject input) ≤
      (LinearMap.trace Complex QubitSpace data).re * traceNorm input := by
  have hdecomp := positivePart_sub_negativePart input hinput
  have hpositive : ∀ pair, LinearMap.IsPositive pair →
      LinearMap.IsPositive (tPairContinuationLinear data nextTrue nextFalse onReject pair) := by
    intro pair hpair
    exact tPairContinuationLinear_positive data nextTrue nextFalse onReject htruePositive
      hfalsePositive hrejectPositive pair hdata hpair
  have htrace : ∀ pair,
      LinearMap.trace Complex QubitSpace
          (tPairContinuationLinear data nextTrue nextFalse onReject pair) =
        LinearMap.trace Complex QubitSpace data *
          LinearMap.trace Complex TwoQubit.TwoQubitSpace pair := by
    intro pair
    exact tPairContinuationLinear_trace data nextTrue nextFalse onReject htrueTrace
      hfalseTrace hrejectTrace pair
  have htrace_re : ∀ pair, LinearMap.IsPositive pair →
      (LinearMap.trace Complex QubitSpace
          (tPairContinuationLinear data nextTrue nextFalse onReject pair)).re =
        (LinearMap.trace Complex QubitSpace data).re *
          (LinearMap.trace Complex TwoQubit.TwoQubitSpace pair).re := by
    intro pair hpair
    rw [htrace]
    have hdataIm : (LinearMap.trace Complex QubitSpace data).im = 0 :=
      (Complex.nonneg_iff.mp hdata.trace_nonneg).2.symm
    have hpairIm : (LinearMap.trace Complex TwoQubit.TwoQubitSpace pair).im = 0 :=
      (Complex.nonneg_iff.mp hpair.trace_nonneg).2.symm
    simp [Complex.mul_re, hdataIm, hpairIm]
  calc
    traceNorm (tPairContinuationLinear data nextTrue nextFalse onReject input) =
        traceNorm
          (tPairContinuationLinear data nextTrue nextFalse onReject (positivePart input) -
            tPairContinuationLinear data nextTrue nextFalse onReject (negativePart input)) := by
          rw [← (tPairContinuationLinear data nextTrue nextFalse onReject).map_sub, hdecomp]
    _ ≤ traceNorm
          (tPairContinuationLinear data nextTrue nextFalse onReject (positivePart input)) +
        traceNorm
          (tPairContinuationLinear data nextTrue nextFalse onReject (negativePart input)) := by
          simpa [sub_eq_add_neg, traceNorm_neg] using traceNorm_add_le
            (tPairContinuationLinear data nextTrue nextFalse onReject (positivePart input))
            (-tPairContinuationLinear data nextTrue nextFalse onReject (negativePart input))
    _ = (LinearMap.trace Complex QubitSpace data).re *
          (LinearMap.trace Complex TwoQubit.TwoQubitSpace (positivePart input)).re +
        (LinearMap.trace Complex QubitSpace data).re *
          (LinearMap.trace Complex TwoQubit.TwoQubitSpace (negativePart input)).re := by
          rw [traceNorm_eq_re_trace_of_positive _
              (hpositive _ (positivePart_positive input)),
            traceNorm_eq_re_trace_of_positive _
              (hpositive _ (negativePart_positive input)),
            htrace_re _ (positivePart_positive input),
            htrace_re _ (negativePart_positive input)]
    _ = (LinearMap.trace Complex QubitSpace data).re *
        (traceNorm (positivePart input) + traceNorm (negativePart input)) := by
          rw [traceNorm_eq_re_trace_of_positive _ (positivePart_positive input),
            traceNorm_eq_re_trace_of_positive _ (negativePart_positive input)]
          ring
    _ = (LinearMap.trace Complex QubitSpace data).re * traceNorm input := by
          rw [traceNorm_eq_sum_parts input hinput]

private theorem tPairInputRaw_difference_le (t : DensityOperator QubitSpace) :
    traceNorm (tPairInputRaw t - tPairInputRaw tMagicState) ≤
      2 * traceNorm (t.toOperator - tMagicState.toOperator) := by
  have hpairPositive : LinearMap.IsPositive
      (TensorProduct.map t.toOperator t.toOperator) := by
    exact ThermalEncoding.tensorMap_positive t.toOperator t.toOperator t.positive t.positive
  have hidealPositive : LinearMap.IsPositive
      (TensorProduct.map tMagicState.toOperator tMagicState.toOperator) := by
    exact ThermalEncoding.tensorMap_positive tMagicState.toOperator tMagicState.toOperator
      tMagicState.positive tMagicState.positive
  have hpairSymmetric :
      (TensorProduct.map t.toOperator t.toOperator -
        TensorProduct.map tMagicState.toOperator tMagicState.toOperator).IsSymmetric :=
    hpairPositive.isSymmetric.sub hidealPositive.isSymmetric
  calc
    traceNorm (tPairInputRaw t - tPairInputRaw tMagicState) =
        traceNorm
          (TwoQubit.tensorRegisterTransport.conjOperator
            (TensorProduct.map t.toOperator t.toOperator -
              TensorProduct.map tMagicState.toOperator tMagicState.toOperator)) := by
          unfold tPairInputRaw
          simp only [← UnitaryTransport.conjOperatorLinearMap_apply]
          rw [← TwoQubit.tensorRegisterTransport.conjOperatorLinearMap.map_sub]
    _ ≤ traceNorm
          (TensorProduct.map t.toOperator t.toOperator -
            TensorProduct.map tMagicState.toOperator tMagicState.toOperator) := by
          exact QuantumChannel.traceNorm_apply_le_of_isSymmetric
            (QuantumChannel.unitaryConj TwoQubit.tensorRegisterTransport) _ hpairSymmetric
    _ ≤ 2 * traceNorm (t.toOperator - tMagicState.toOperator) :=
      traceNorm_tensor_pair_resource_le t tMagicState

private theorem tRejectedDataRaw_trace_re_le
    (data : Operator QubitSpace) (t : DensityOperator QubitSpace)
    (hdata : LinearMap.IsPositive data) :
    (LinearMap.trace Complex QubitSpace (tRejectedDataRaw data t)).re ≤
      (LinearMap.trace Complex QubitSpace data).re := by
  have htruePositive := tPairBranchRaw_positive t true
  have hfalsePositive := tPairBranchRaw_positive t false
  have hdataRe : 0 ≤ (LinearMap.trace Complex QubitSpace data).re :=
    (Complex.nonneg_iff.mp hdata.trace_nonneg).1
  have hfalseRe : 0 ≤
      (LinearMap.trace Complex TwoQubit.TwoQubitSpace (tPairBranchRaw t false)).re :=
    (Complex.nonneg_iff.mp hfalsePositive.trace_nonneg).1
  have hsum := congrArg Complex.re (tPairBranchRaw_trace_sum t)
  have hsumRe :
      (LinearMap.trace Complex TwoQubit.TwoQubitSpace (tPairBranchRaw t true)).re +
        (LinearMap.trace Complex TwoQubit.TwoQubitSpace (tPairBranchRaw t false)).re = 1 := by
    simpa [Complex.add_re] using hsum
  have hfalseLe :
      (LinearMap.trace Complex TwoQubit.TwoQubitSpace (tPairBranchRaw t false)).re ≤ 1 := by
    have htrueRe : 0 ≤
        (LinearMap.trace Complex TwoQubit.TwoQubitSpace (tPairBranchRaw t true)).re :=
      (Complex.nonneg_iff.mp htruePositive.trace_nonneg).1
    linarith
  have hdataIm : (LinearMap.trace Complex QubitSpace data).im = 0 :=
    (Complex.nonneg_iff.mp hdata.trace_nonneg).2.symm
  have hfalseIm :
      (LinearMap.trace Complex TwoQubit.TwoQubitSpace (tPairBranchRaw t false)).im = 0 :=
    (Complex.nonneg_iff.mp hfalsePositive.trace_nonneg).2.symm
  rw [tRejectedDataRaw_trace, Complex.mul_re]
  simp [hdataIm, hfalseIm]
  exact mul_le_of_le_one_right hdataRe hfalseLe

private theorem tSupplyAggregateLinear_continuation_stable
    (t : DensityOperator QubitSpace)
    (nextTrueActual nextFalseActual nextTrueIdeal nextFalseIdeal :
      Operator QubitSpace →ₗ[Complex] Operator QubitSpace)
    (budget delta : Real) (hbudget : 0 ≤ budget) (hdelta : 0 ≤ delta)
    (htrue : ∀ raw, LinearMap.IsPositive raw →
      traceNorm (nextTrueActual raw - nextTrueIdeal raw) ≤
        budget * (LinearMap.trace Complex QubitSpace raw).re * delta)
    (hfalse : ∀ raw, LinearMap.IsPositive raw →
      traceNorm (nextFalseActual raw - nextFalseIdeal raw) ≤
        budget * (LinearMap.trace Complex QubitSpace raw).re * delta) :
    ∀ (attempts : Nat) (data : Operator QubitSpace), LinearMap.IsPositive data →
      traceNorm
        (tSupplyAggregateLinear t attempts nextTrueActual nextFalseActual data -
          tSupplyAggregateLinear t attempts nextTrueIdeal nextFalseIdeal data) ≤
        budget * (LinearMap.trace Complex QubitSpace data).re * delta := by
  intro attempts
  induction attempts with
  | zero =>
      intro data hdata
      have hzero : traceNorm (0 : Operator QubitSpace) = 0 :=
        (traceNorm_eq_zero_iff 0).mpr rfl
      have hdataRe : 0 ≤ (LinearMap.trace Complex QubitSpace data).re :=
        (Complex.nonneg_iff.mp hdata.trace_nonneg).1
      simpa [tSupplyAggregateLinear, hzero] using
        mul_nonneg (mul_nonneg hbudget hdataRe) hdelta
  | succ attempts ih =>
      intro data hdata
      have haccepted := tAcceptedPhaseRaw_positive t
      have htruePositive : LinearMap.IsPositive
          (phaseBranchRaw (tAcceptedPhaseRaw t) data true) :=
        phaseBranchRaw_positive _ _ haccepted hdata true
      have hfalsePositive : LinearMap.IsPositive
          (phaseBranchRaw (tAcceptedPhaseRaw t) data false) :=
        phaseBranchRaw_positive _ _ haccepted hdata false
      have hrejectPositive : LinearMap.IsPositive (tRejectedDataRaw data t) :=
        tRejectedDataRaw_positive data t hdata
      have hphaseTrace := congrArg Complex.re
        (phaseBranchRaw_trace_sum (tAcceptedPhaseRaw t) data)
      rw [tAcceptedPhaseRaw_trace] at hphaseTrace
      have hrejectTrace := congrArg Complex.re (tRejectedDataRaw_trace data t)
      have hpairTrace := congrArg Complex.re (tPairBranchRaw_trace_sum t)
      have hdataIm : (LinearMap.trace Complex QubitSpace data).im = 0 :=
        (Complex.nonneg_iff.mp hdata.trace_nonneg).2.symm
      have htruePairIm :
          (LinearMap.trace Complex TwoQubit.TwoQubitSpace (tPairBranchRaw t true)).im = 0 :=
        (Complex.nonneg_iff.mp (tPairBranchRaw_positive t true).trace_nonneg).2.symm
      have hfalsePairIm :
          (LinearMap.trace Complex TwoQubit.TwoQubitSpace (tPairBranchRaw t false)).im = 0 :=
        (Complex.nonneg_iff.mp (tPairBranchRaw_positive t false).trace_nonneg).2.symm
      have hmass :
          (LinearMap.trace Complex QubitSpace
              (phaseBranchRaw (tAcceptedPhaseRaw t) data true)).re +
            (LinearMap.trace Complex QubitSpace
              (phaseBranchRaw (tAcceptedPhaseRaw t) data false)).re +
            (LinearMap.trace Complex QubitSpace (tRejectedDataRaw data t)).re =
              (LinearMap.trace Complex QubitSpace data).re := by
        rw [← Complex.add_re, hphaseTrace, hrejectTrace]
        simp [Complex.add_re, Complex.mul_re, hdataIm, htruePairIm, hfalsePairIm] at hpairTrace ⊢
        calc
          (LinearMap.trace Complex QubitSpace data).re *
              (LinearMap.trace Complex TwoQubit.TwoQubitSpace (tPairBranchRaw t true)).re +
            (LinearMap.trace Complex QubitSpace data).re *
              (LinearMap.trace Complex TwoQubit.TwoQubitSpace (tPairBranchRaw t false)).re =
              (LinearMap.trace Complex QubitSpace data).re *
                ((LinearMap.trace Complex TwoQubit.TwoQubitSpace (tPairBranchRaw t true)).re +
                  (LinearMap.trace Complex TwoQubit.TwoQubitSpace (tPairBranchRaw t false)).re) := by
                ring
          _ = (LinearMap.trace Complex QubitSpace data).re := by
                rw [hpairTrace, mul_one]
      have hsplit :
          traceNorm
              (tSupplyAggregateLinear t (attempts + 1) nextTrueActual nextFalseActual data -
                tSupplyAggregateLinear t (attempts + 1) nextTrueIdeal nextFalseIdeal data) ≤
            traceNorm
              (nextTrueActual (phaseBranchRaw (tAcceptedPhaseRaw t) data true) -
                nextTrueIdeal (phaseBranchRaw (tAcceptedPhaseRaw t) data true)) +
              traceNorm
                (nextFalseActual (phaseBranchRaw (tAcceptedPhaseRaw t) data false) -
                  nextFalseIdeal (phaseBranchRaw (tAcceptedPhaseRaw t) data false)) +
                traceNorm
                  (tSupplyAggregateLinear t attempts nextTrueActual nextFalseActual
                      (tRejectedDataRaw data t) -
                    tSupplyAggregateLinear t attempts nextTrueIdeal nextFalseIdeal
                      (tRejectedDataRaw data t)) := by
        simp only [tSupplyAggregateLinear, LinearMap.add_apply, LinearMap.comp_apply,
          phaseBranchRawLinear_apply, tRejectedDataRawLinear_apply]
        calc
          traceNorm
              ((nextTrueActual (phaseBranchRaw (tAcceptedPhaseRaw t) data true) +
                  nextFalseActual (phaseBranchRaw (tAcceptedPhaseRaw t) data false) +
                  tSupplyAggregateLinear t attempts nextTrueActual nextFalseActual
                    (tRejectedDataRaw data t)) -
                (nextTrueIdeal (phaseBranchRaw (tAcceptedPhaseRaw t) data true) +
                  nextFalseIdeal (phaseBranchRaw (tAcceptedPhaseRaw t) data false) +
                  tSupplyAggregateLinear t attempts nextTrueIdeal nextFalseIdeal
                    (tRejectedDataRaw data t))) =
              traceNorm
                ((nextTrueActual (phaseBranchRaw (tAcceptedPhaseRaw t) data true) -
                    nextTrueIdeal (phaseBranchRaw (tAcceptedPhaseRaw t) data true)) +
                  (nextFalseActual (phaseBranchRaw (tAcceptedPhaseRaw t) data false) -
                    nextFalseIdeal (phaseBranchRaw (tAcceptedPhaseRaw t) data false)) +
                  (tSupplyAggregateLinear t attempts nextTrueActual nextFalseActual
                      (tRejectedDataRaw data t) -
                    tSupplyAggregateLinear t attempts nextTrueIdeal nextFalseIdeal
                      (tRejectedDataRaw data t))) := by
                congr 1
                module
          _ ≤ _ := by
            calc
              traceNorm
                  ((nextTrueActual (phaseBranchRaw (tAcceptedPhaseRaw t) data true) -
                      nextTrueIdeal (phaseBranchRaw (tAcceptedPhaseRaw t) data true)) +
                    (nextFalseActual (phaseBranchRaw (tAcceptedPhaseRaw t) data false) -
                      nextFalseIdeal (phaseBranchRaw (tAcceptedPhaseRaw t) data false)) +
                    (tSupplyAggregateLinear t attempts nextTrueActual nextFalseActual
                        (tRejectedDataRaw data t) -
                      tSupplyAggregateLinear t attempts nextTrueIdeal nextFalseIdeal
                        (tRejectedDataRaw data t))) ≤
                  traceNorm
                    ((nextTrueActual (phaseBranchRaw (tAcceptedPhaseRaw t) data true) -
                        nextTrueIdeal (phaseBranchRaw (tAcceptedPhaseRaw t) data true)) +
                      (nextFalseActual (phaseBranchRaw (tAcceptedPhaseRaw t) data false) -
                        nextFalseIdeal (phaseBranchRaw (tAcceptedPhaseRaw t) data false))) +
                    traceNorm
                      (tSupplyAggregateLinear t attempts nextTrueActual nextFalseActual
                          (tRejectedDataRaw data t) -
                        tSupplyAggregateLinear t attempts nextTrueIdeal nextFalseIdeal
                          (tRejectedDataRaw data t)) :=
                traceNorm_add_le _ _
              _ ≤ _ := by
                exact add_le_add (traceNorm_add_le _ _) (le_refl _)
      calc
        traceNorm
            (tSupplyAggregateLinear t (attempts + 1) nextTrueActual nextFalseActual data -
              tSupplyAggregateLinear t (attempts + 1) nextTrueIdeal nextFalseIdeal data) ≤
            traceNorm
              (nextTrueActual (phaseBranchRaw (tAcceptedPhaseRaw t) data true) -
                nextTrueIdeal (phaseBranchRaw (tAcceptedPhaseRaw t) data true)) +
              traceNorm
                (nextFalseActual (phaseBranchRaw (tAcceptedPhaseRaw t) data false) -
                  nextFalseIdeal (phaseBranchRaw (tAcceptedPhaseRaw t) data false)) +
                traceNorm
                  (tSupplyAggregateLinear t attempts nextTrueActual nextFalseActual
                      (tRejectedDataRaw data t) -
                    tSupplyAggregateLinear t attempts nextTrueIdeal nextFalseIdeal
                      (tRejectedDataRaw data t)) := hsplit
        _ ≤ budget *
              (LinearMap.trace Complex QubitSpace
                (phaseBranchRaw (tAcceptedPhaseRaw t) data true)).re * delta +
            budget *
              (LinearMap.trace Complex QubitSpace
                (phaseBranchRaw (tAcceptedPhaseRaw t) data false)).re * delta +
            budget * (LinearMap.trace Complex QubitSpace (tRejectedDataRaw data t)).re *
              delta := by
            gcongr
            · exact htrue _ htruePositive
            · exact hfalse _ hfalsePositive
            · exact ih (tRejectedDataRaw data t) hrejectPositive
        _ = budget * (LinearMap.trace Complex QubitSpace data).re * delta := by
            rw [← hmass]
            ring

private theorem tSupplyAggregateLinear_positive
    (t : DensityOperator QubitSpace)
    (nextTrue nextFalse : Operator QubitSpace →ₗ[Complex] Operator QubitSpace)
    (htrue : ∀ raw, LinearMap.IsPositive raw → LinearMap.IsPositive (nextTrue raw))
    (hfalse : ∀ raw, LinearMap.IsPositive raw → LinearMap.IsPositive (nextFalse raw)) :
    ∀ (attempts : Nat) (data : Operator QubitSpace),
      LinearMap.IsPositive data →
      LinearMap.IsPositive (tSupplyAggregateLinear t attempts nextTrue nextFalse data) := by
  intro attempts
  induction attempts with
  | zero =>
      intro data hdata
      simpa [tSupplyAggregateLinear] using hdata
  | succ attempts ih =>
      intro data hdata
      have htail := ih (tRejectedDataRaw data t) (tRejectedDataRaw_positive data t hdata)
      have haccepted := tAcceptedPhaseRaw_positive t
      exact (LinearMap.IsPositive.add (LinearMap.IsPositive.add
          (htrue _ (phaseBranchRaw_positive _ _ haccepted hdata true))
          (hfalse _ (phaseBranchRaw_positive _ _ haccepted hdata false))) htail)

private theorem tSupplyAggregateLinear_trace
    (t : DensityOperator QubitSpace)
    (nextTrue nextFalse : Operator QubitSpace →ₗ[Complex] Operator QubitSpace)
    (htrue : ∀ raw,
      LinearMap.trace Complex QubitSpace (nextTrue raw) = LinearMap.trace Complex QubitSpace raw)
    (hfalse : ∀ raw,
      LinearMap.trace Complex QubitSpace (nextFalse raw) = LinearMap.trace Complex QubitSpace raw) :
    ∀ (attempts : Nat) (data : Operator QubitSpace),
      LinearMap.trace Complex QubitSpace
        (tSupplyAggregateLinear t attempts nextTrue nextFalse data) =
        LinearMap.trace Complex QubitSpace data := by
  intro attempts
  induction attempts with
  | zero =>
      intro data
      simp [tSupplyAggregateLinear]
  | succ attempts ih =>
      intro data
      simp only [tSupplyAggregateLinear, LinearMap.add_apply, LinearMap.comp_apply,
        phaseBranchRawLinear_apply]
      rw [map_add, map_add, htrue, hfalse, ih, phaseBranchRaw_trace_sum,
        tAcceptedPhaseRaw_trace, tRejectedDataRawLinear_apply, tRejectedDataRaw_trace,
        ← mul_add, tPairBranchRaw_trace_sum, mul_one]

private theorem tSupplyAggregateLinear_source_stable
    (t : DensityOperator QubitSpace)
    (nextTrue nextFalse : Operator QubitSpace →ₗ[Complex] Operator QubitSpace)
    (htruePositive : ∀ raw, LinearMap.IsPositive raw → LinearMap.IsPositive (nextTrue raw))
    (hfalsePositive : ∀ raw, LinearMap.IsPositive raw → LinearMap.IsPositive (nextFalse raw))
    (htrueTrace : ∀ raw,
      LinearMap.trace Complex QubitSpace (nextTrue raw) = LinearMap.trace Complex QubitSpace raw)
    (hfalseTrace : ∀ raw,
      LinearMap.trace Complex QubitSpace (nextFalse raw) = LinearMap.trace Complex QubitSpace raw) :
    ∀ (attempts : Nat) (data : Operator QubitSpace), LinearMap.IsPositive data →
      traceNorm
        (tSupplyAggregateLinear t attempts nextTrue nextFalse data -
          tSupplyAggregateLinear tMagicState attempts nextTrue nextFalse data) ≤
        (2 * attempts : Real) * (LinearMap.trace Complex QubitSpace data).re *
          traceNorm (t.toOperator - tMagicState.toOperator) := by
  intro attempts
  induction attempts with
  | zero =>
      intro data hdata
      have hzero : traceNorm (0 : Operator QubitSpace) = 0 :=
        (traceNorm_eq_zero_iff 0).mpr rfl
      simp [tSupplyAggregateLinear, hzero]
  | succ attempts ih =>
      intro data hdata
      let actualTail := tSupplyAggregateLinear t attempts nextTrue nextFalse
      let idealTail := tSupplyAggregateLinear tMagicState attempts nextTrue nextFalse
      have hrejectPositive : LinearMap.IsPositive (tRejectedDataRaw data t) :=
        tRejectedDataRaw_positive data t hdata
      have hrejectLe :
          (LinearMap.trace Complex QubitSpace (tRejectedDataRaw data t)).re ≤
            (LinearMap.trace Complex QubitSpace data).re :=
        tRejectedDataRaw_trace_re_le data t hdata
      have hfuture :
          traceNorm
            (tPairContinuationLinear data nextTrue nextFalse actualTail (tPairInputRaw t) -
              tPairContinuationLinear data nextTrue nextFalse idealTail (tPairInputRaw t)) ≤
            (2 * attempts : Real) * (LinearMap.trace Complex QubitSpace data).re *
              traceNorm (t.toOperator - tMagicState.toOperator) := by
        have hfutureEq :
            tPairContinuationLinear data nextTrue nextFalse actualTail (tPairInputRaw t) -
              tPairContinuationLinear data nextTrue nextFalse idealTail (tPairInputRaw t) =
              actualTail (tRejectedDataRaw data t) - idealTail (tRejectedDataRaw data t) := by
          rw [tPairContinuationLinear_tPairInput_apply,
            tPairContinuationLinear_tPairInput_apply]
          module
        rw [hfutureEq]
        calc
          traceNorm (actualTail (tRejectedDataRaw data t) -
              idealTail (tRejectedDataRaw data t)) ≤
              (2 * attempts : Real) *
                (LinearMap.trace Complex QubitSpace (tRejectedDataRaw data t)).re *
                  traceNorm (t.toOperator - tMagicState.toOperator) := by
            exact ih (tRejectedDataRaw data t) hrejectPositive
          _ ≤ (2 * attempts : Real) * (LinearMap.trace Complex QubitSpace data).re *
                traceNorm (t.toOperator - tMagicState.toOperator) := by
            have hcoefficient : 0 ≤ (2 * attempts : Real) := by positivity
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hrejectLe hcoefficient)
              (traceNorm_nonneg _)
      have hidealTailPositive : ∀ raw, LinearMap.IsPositive raw →
          LinearMap.IsPositive (idealTail raw) := by
        intro raw hraw
        exact tSupplyAggregateLinear_positive tMagicState nextTrue nextFalse
          htruePositive hfalsePositive attempts raw hraw
      have hidealTailTrace : ∀ raw,
          LinearMap.trace Complex QubitSpace (idealTail raw) =
            LinearMap.trace Complex QubitSpace raw := by
        intro raw
        exact tSupplyAggregateLinear_trace tMagicState nextTrue nextFalse
          htrueTrace hfalseTrace attempts raw
      have hpairActualPositive : LinearMap.IsPositive (tPairInputRaw t) :=
        tPairInputRaw_positive t
      have hpairIdealPositive : LinearMap.IsPositive (tPairInputRaw tMagicState) :=
        tPairInputRaw_positive tMagicState
      have hpairSymmetric :
          (tPairInputRaw t - tPairInputRaw tMagicState).IsSymmetric :=
        hpairActualPositive.isSymmetric.sub hpairIdealPositive.isSymmetric
      have hdataTrace : 0 ≤ (LinearMap.trace Complex QubitSpace data).re :=
        (Complex.nonneg_iff.mp hdata.trace_nonneg).1
      have hcurrent :
          traceNorm
            (tPairContinuationLinear data nextTrue nextFalse idealTail
              (tPairInputRaw t - tPairInputRaw tMagicState)) ≤
            2 * (LinearMap.trace Complex QubitSpace data).re *
              traceNorm (t.toOperator - tMagicState.toOperator) := by
        calc
          traceNorm
              (tPairContinuationLinear data nextTrue nextFalse idealTail
                (tPairInputRaw t - tPairInputRaw tMagicState)) ≤
              (LinearMap.trace Complex QubitSpace data).re *
                traceNorm (tPairInputRaw t - tPairInputRaw tMagicState) := by
            exact tPairContinuationLinear_traceNorm_le data nextTrue nextFalse idealTail
              htruePositive hfalsePositive hidealTailPositive htrueTrace hfalseTrace
              hidealTailTrace _ hdata hpairSymmetric
          _ ≤ (LinearMap.trace Complex QubitSpace data).re *
                (2 * traceNorm (t.toOperator - tMagicState.toOperator)) := by
            exact mul_le_mul_of_nonneg_left (tPairInputRaw_difference_le t) hdataTrace
          _ = 2 * (LinearMap.trace Complex QubitSpace data).re *
                traceNorm (t.toOperator - tMagicState.toOperator) := by ring
      have hactual :
          tSupplyAggregateLinear t (attempts + 1) nextTrue nextFalse data =
            tPairContinuationLinear data nextTrue nextFalse actualTail (tPairInputRaw t) := by
        rw [tPairContinuationLinear_tPairInput_apply]
        rfl
      have hideal :
          tSupplyAggregateLinear tMagicState (attempts + 1) nextTrue nextFalse data =
            tPairContinuationLinear data nextTrue nextFalse idealTail
              (tPairInputRaw tMagicState) := by
        rw [tPairContinuationLinear_tPairInput_apply]
        rfl
      rw [hactual, hideal]
      have htele :
          tPairContinuationLinear data nextTrue nextFalse actualTail (tPairInputRaw t) -
              tPairContinuationLinear data nextTrue nextFalse idealTail
                (tPairInputRaw tMagicState) =
            (tPairContinuationLinear data nextTrue nextFalse actualTail (tPairInputRaw t) -
              tPairContinuationLinear data nextTrue nextFalse idealTail (tPairInputRaw t)) +
            tPairContinuationLinear data nextTrue nextFalse idealTail
              (tPairInputRaw t - tPairInputRaw tMagicState) := by
        calc
          tPairContinuationLinear data nextTrue nextFalse actualTail (tPairInputRaw t) -
              tPairContinuationLinear data nextTrue nextFalse idealTail
                (tPairInputRaw tMagicState) =
              (tPairContinuationLinear data nextTrue nextFalse actualTail (tPairInputRaw t) -
                tPairContinuationLinear data nextTrue nextFalse idealTail (tPairInputRaw t)) +
              (tPairContinuationLinear data nextTrue nextFalse idealTail (tPairInputRaw t) -
                tPairContinuationLinear data nextTrue nextFalse idealTail
                  (tPairInputRaw tMagicState)) := by
                module
          _ = _ := by
                rw [← (tPairContinuationLinear data nextTrue nextFalse idealTail).map_sub]
      rw [htele]
      calc
        traceNorm
            ((tPairContinuationLinear data nextTrue nextFalse actualTail (tPairInputRaw t) -
                tPairContinuationLinear data nextTrue nextFalse idealTail (tPairInputRaw t)) +
              tPairContinuationLinear data nextTrue nextFalse idealTail
                (tPairInputRaw t - tPairInputRaw tMagicState)) ≤
            traceNorm
              (tPairContinuationLinear data nextTrue nextFalse actualTail (tPairInputRaw t) -
                tPairContinuationLinear data nextTrue nextFalse idealTail (tPairInputRaw t)) +
              traceNorm
                (tPairContinuationLinear data nextTrue nextFalse idealTail
                  (tPairInputRaw t - tPairInputRaw tMagicState)) :=
          traceNorm_add_le _ _
        _ ≤ (2 * attempts : Real) * (LinearMap.trace Complex QubitSpace data).re *
              traceNorm (t.toOperator - tMagicState.toOperator) +
            2 * (LinearMap.trace Complex QubitSpace data).re *
              traceNorm (t.toOperator - tMagicState.toOperator) :=
          add_le_add hfuture hcurrent
        _ = (2 * ((attempts + 1 : Nat) : Real)) *
              (LinearMap.trace Complex QubitSpace data).re *
                traceNorm (t.toOperator - tMagicState.toOperator) := by
          norm_num only [Nat.cast_add, Nat.cast_one]
          ring

private theorem tRetryAggregateLinear_positive
    (t : DensityOperator QubitSpace) (pairAttempts : Nat) (target : ZMod 12) :
    ∀ (remaining : Nat) (position : ZMod 12) (data : Operator QubitSpace),
      LinearMap.IsPositive data →
      LinearMap.IsPositive (tRetryAggregateLinear t pairAttempts target remaining position data) := by
  intro remaining
  induction remaining with
  | zero =>
      intro position data hdata
      simpa [tRetryAggregateLinear] using hdata
  | succ remaining ih =>
      intro position data hdata
      by_cases htarget : position = target
      · simpa [tRetryAggregateLinear, htarget] using hdata
      · simpa [tRetryAggregateLinear, htarget] using tSupplyAggregateLinear_positive t
          (tRetryAggregateLinear t pairAttempts target remaining (position + 1))
          (tRetryAggregateLinear t pairAttempts target remaining (position - 1))
          (fun raw hraw => ih (position + 1) raw hraw)
          (fun raw hraw => ih (position - 1) raw hraw)
          pairAttempts data hdata

private theorem tRetryAggregateLinear_trace
    (t : DensityOperator QubitSpace) (pairAttempts : Nat) (target : ZMod 12) :
    ∀ (remaining : Nat) (position : ZMod 12) (data : Operator QubitSpace),
      LinearMap.trace Complex QubitSpace
        (tRetryAggregateLinear t pairAttempts target remaining position data) =
        LinearMap.trace Complex QubitSpace data := by
  intro remaining
  induction remaining with
  | zero =>
      intro position data
      simp [tRetryAggregateLinear]
  | succ remaining ih =>
      intro position data
      by_cases htarget : position = target
      · simp [tRetryAggregateLinear, htarget]
      · simpa [tRetryAggregateLinear, htarget] using tSupplyAggregateLinear_trace t
          (tRetryAggregateLinear t pairAttempts target remaining (position + 1))
          (tRetryAggregateLinear t pairAttempts target remaining (position - 1))
          (fun raw => ih (position + 1) raw)
          (fun raw => ih (position - 1) raw)
          pairAttempts data

/-- A literal T retry aggregate charges a two-resource source replacement at
each reached phase site; the bounded supplier transports the remaining phase
continuation budget without multiplying it by its retry count. -/
private theorem tRetryAggregateLinear_stable
    (t : DensityOperator QubitSpace) (pairAttempts : Nat) (target : ZMod 12)
    (remaining : Nat) :
    ∀ (position : ZMod 12) (data : Operator QubitSpace),
      LinearMap.IsPositive data →
      traceNorm
        (tRetryAggregateLinear t pairAttempts target remaining position data -
          tRetryAggregateLinear tMagicState pairAttempts target remaining position data) ≤
        (2 * pairAttempts * remaining : Real) *
          (LinearMap.trace Complex QubitSpace data).re *
            traceNorm (t.toOperator - tMagicState.toOperator) := by
  induction remaining with
  | zero =>
      intro position data hdata
      have hzero : traceNorm (0 : Operator QubitSpace) = 0 :=
        (traceNorm_eq_zero_iff 0).mpr rfl
      simp [tRetryAggregateLinear, hzero]
  | succ remaining ih =>
      intro position data hdata
      by_cases htarget : position = target
      · have hright : 0 ≤ (2 * pairAttempts * (remaining + 1) : Real) *
            (LinearMap.trace Complex QubitSpace data).re *
              traceNorm (t.toOperator - tMagicState.toOperator) := by
            have hdataTrace : 0 ≤ (LinearMap.trace Complex QubitSpace data).re :=
              (Complex.nonneg_iff.mp hdata.trace_nonneg).1
            have hcoefficient : 0 ≤ (2 * pairAttempts * (remaining + 1) : Real) := by
              exact_mod_cast Nat.zero_le (2 * pairAttempts * (remaining + 1))
            exact mul_nonneg (mul_nonneg hcoefficient hdataTrace) (traceNorm_nonneg _)
        have hzero : traceNorm (0 : Operator QubitSpace) = 0 :=
          (traceNorm_eq_zero_iff 0).mpr rfl
        simpa [tRetryAggregateLinear, htarget, hzero] using hright
      · let nextTrueActual :=
          tRetryAggregateLinear t pairAttempts target remaining (position + 1)
        let nextFalseActual :=
          tRetryAggregateLinear t pairAttempts target remaining (position - 1)
        let nextTrueIdeal :=
          tRetryAggregateLinear tMagicState pairAttempts target remaining (position + 1)
        let nextFalseIdeal :=
          tRetryAggregateLinear tMagicState pairAttempts target remaining (position - 1)
        have hnextTrueActualPositive : ∀ raw, LinearMap.IsPositive raw →
            LinearMap.IsPositive (nextTrueActual raw) := by
          intro raw hraw
          exact tRetryAggregateLinear_positive t pairAttempts target remaining
            (position + 1) raw hraw
        have hnextFalseActualPositive : ∀ raw, LinearMap.IsPositive raw →
            LinearMap.IsPositive (nextFalseActual raw) := by
          intro raw hraw
          exact tRetryAggregateLinear_positive t pairAttempts target remaining
            (position - 1) raw hraw
        have hnextTrueActualTrace : ∀ raw,
            LinearMap.trace Complex QubitSpace (nextTrueActual raw) =
              LinearMap.trace Complex QubitSpace raw := by
          intro raw
          exact tRetryAggregateLinear_trace t pairAttempts target remaining
            (position + 1) raw
        have hnextFalseActualTrace : ∀ raw,
            LinearMap.trace Complex QubitSpace (nextFalseActual raw) =
              LinearMap.trace Complex QubitSpace raw := by
          intro raw
          exact tRetryAggregateLinear_trace t pairAttempts target remaining
            (position - 1) raw
        have hsource :
            traceNorm
              (tSupplyAggregateLinear t pairAttempts nextTrueActual nextFalseActual data -
                tSupplyAggregateLinear tMagicState pairAttempts
                  nextTrueActual nextFalseActual data) ≤
              (2 * pairAttempts : Real) *
                (LinearMap.trace Complex QubitSpace data).re *
                  traceNorm (t.toOperator - tMagicState.toOperator) := by
          exact tSupplyAggregateLinear_source_stable t nextTrueActual nextFalseActual
            hnextTrueActualPositive hnextFalseActualPositive
            hnextTrueActualTrace hnextFalseActualTrace pairAttempts data hdata
        have hbudget : 0 ≤ (2 * pairAttempts * remaining : Real) := by positivity
        have hdelta : 0 ≤ traceNorm (t.toOperator - tMagicState.toOperator) :=
          traceNorm_nonneg _
        have hcontinuation :
            traceNorm
              (tSupplyAggregateLinear tMagicState pairAttempts
                  nextTrueActual nextFalseActual data -
                tSupplyAggregateLinear tMagicState pairAttempts
                  nextTrueIdeal nextFalseIdeal data) ≤
              (2 * pairAttempts * remaining : Real) *
                (LinearMap.trace Complex QubitSpace data).re *
                  traceNorm (t.toOperator - tMagicState.toOperator) := by
          exact tSupplyAggregateLinear_continuation_stable tMagicState
            nextTrueActual nextFalseActual nextTrueIdeal nextFalseIdeal
            (2 * pairAttempts * remaining : Real)
            (traceNorm (t.toOperator - tMagicState.toOperator)) hbudget hdelta
            (fun raw hraw => ih (position + 1) raw hraw)
            (fun raw hraw => ih (position - 1) raw hraw)
            pairAttempts data hdata
        have hactual :
            tRetryAggregateLinear t pairAttempts target (remaining + 1) position data =
              tSupplyAggregateLinear t pairAttempts nextTrueActual nextFalseActual data := by
          simp [tRetryAggregateLinear, htarget, nextTrueActual, nextFalseActual]
        have hideal :
            tRetryAggregateLinear tMagicState pairAttempts target (remaining + 1) position data =
              tSupplyAggregateLinear tMagicState pairAttempts nextTrueIdeal nextFalseIdeal data := by
          simp [tRetryAggregateLinear, htarget, nextTrueIdeal, nextFalseIdeal]
        rw [hactual, hideal]
        have htele :
            tSupplyAggregateLinear t pairAttempts nextTrueActual nextFalseActual data -
              tSupplyAggregateLinear tMagicState pairAttempts nextTrueIdeal nextFalseIdeal data =
            (tSupplyAggregateLinear t pairAttempts nextTrueActual nextFalseActual data -
              tSupplyAggregateLinear tMagicState pairAttempts
                nextTrueActual nextFalseActual data) +
            (tSupplyAggregateLinear tMagicState pairAttempts
                nextTrueActual nextFalseActual data -
              tSupplyAggregateLinear tMagicState pairAttempts
                nextTrueIdeal nextFalseIdeal data) := by
          module
        rw [htele]
        calc
          traceNorm
              ((tSupplyAggregateLinear t pairAttempts nextTrueActual nextFalseActual data -
                  tSupplyAggregateLinear tMagicState pairAttempts
                    nextTrueActual nextFalseActual data) +
                (tSupplyAggregateLinear tMagicState pairAttempts
                    nextTrueActual nextFalseActual data -
                  tSupplyAggregateLinear tMagicState pairAttempts
                    nextTrueIdeal nextFalseIdeal data)) ≤
              traceNorm
                (tSupplyAggregateLinear t pairAttempts nextTrueActual nextFalseActual data -
                  tSupplyAggregateLinear tMagicState pairAttempts
                    nextTrueActual nextFalseActual data) +
                traceNorm
                  (tSupplyAggregateLinear tMagicState pairAttempts
                    nextTrueActual nextFalseActual data -
                  tSupplyAggregateLinear tMagicState pairAttempts
                    nextTrueIdeal nextFalseIdeal data) :=
            traceNorm_add_le _ _
          _ ≤ (2 * pairAttempts : Real) *
                (LinearMap.trace Complex QubitSpace data).re *
                  traceNorm (t.toOperator - tMagicState.toOperator) +
              (2 * pairAttempts * remaining : Real) *
                (LinearMap.trace Complex QubitSpace data).re *
                  traceNorm (t.toOperator - tMagicState.toOperator) :=
            add_le_add hsource hcontinuation
          _ = (2 * (pairAttempts : Real) * ((remaining + 1 : Nat) : Real)) *
                (LinearMap.trace Complex QubitSpace data).re *
                  traceNorm (t.toOperator - tMagicState.toOperator) := by
            norm_num only [Nat.cast_add, Nat.cast_mul, Nat.cast_one]
            ring

/-- Aggregate a concrete supplier outcome list through its phase and
exhaustion continuations. -/
private def tSupplyAggregateValue
    (nextTrue nextFalse : Operator QubitSpace →ₗ[Complex] Operator QubitSpace) :
    List BK05TSupplyOutcome → Operator QubitSpace
  | [] => 0
  | .accepted _ _ data phaseResource :: outcomes =>
      nextTrue (phaseBranchRaw phaseResource data true) +
        nextFalse (phaseBranchRaw phaseResource data false) +
        tSupplyAggregateValue nextTrue nextFalse outcomes
  | .exhausted _ _ data :: outcomes =>
      data + tSupplyAggregateValue nextTrue nextFalse outcomes

private theorem tSupplyAggregateLinear_value
    (t : DensityOperator QubitSpace)
    (nextTrue nextFalse : Operator QubitSpace →ₗ[Complex] Operator QubitSpace) :
    ∀ (attempts : Nat) (ledger : ResourceLedger BK05ResourceToken)
      (history : List Bool) (data : Operator QubitSpace),
      tSupplyAggregateLinear t attempts nextTrue nextFalse data =
        tSupplyAggregateValue nextTrue nextFalse (tSupply t attempts ledger history data) := by
  intro attempts
  induction attempts with
  | zero =>
      intro ledger history data
      simp [tSupply, tSupplyAggregateLinear, tSupplyAggregateValue]
  | succ attempts ih =>
      intro ledger history data
      let nextLedger := ledger + ({.t, .t} : ResourceLedger BK05ResourceToken)
      simp only [tSupply, tSupplyAggregateLinear, LinearMap.add_apply, LinearMap.comp_apply,
        phaseBranchRawLinear_apply, tSupplyAggregateValue]
      rw [tRejectedDataRawLinear_apply,
        ih nextLedger (false :: history) (tRejectedDataRaw data t)]

/-- The nested linear carrier is definitionally the aggregate of the literal
T retry tree, including the supplier's explicit exhausted-pair leaves. -/
private theorem tRetryAggregateLinear_apply
    (t : DensityOperator QubitSpace) (pairAttempts : Nat) (target : ZMod 12)
    (remaining : Nat) :
    ∀ (position : ZMod 12) (ledger : ResourceLedger BK05ResourceToken)
      (history : List Bool) (data : Operator QubitSpace),
      tRetryAggregateLinear t pairAttempts target remaining position data =
        rawAggregate (tRetry t pairAttempts target remaining position ledger history data) := by
  induction remaining with
  | zero =>
      intro position ledger history data
      by_cases htarget : position = target <;>
        simp [tRetry, tRetryAggregateLinear, rawAggregate, htarget]
  | succ remaining ih =>
      intro position ledger history data
      by_cases htarget : position = target
      · simp [tRetry, tRetryAggregateLinear, rawAggregate, htarget]
      · rw [tRetry, if_neg htarget]
        let continuation : BK05TSupplyOutcome → List BK05RawLeaf := fun supplied =>
          match supplied with
          | .accepted suppliedLedger suppliedHistory suppliedData phaseResource =>
              tRetry t pairAttempts target remaining (position + 1) suppliedLedger
                  (true :: suppliedHistory)
                  (phaseBranchRaw phaseResource suppliedData true)
                ++
              tRetry t pairAttempts target remaining (position - 1) suppliedLedger
                  (false :: suppliedHistory)
                  (phaseBranchRaw phaseResource suppliedData false)
          | .exhausted suppliedLedger suppliedHistory suppliedData =>
              [⟨.tPairExhausted, suppliedHistory, suppliedLedger, suppliedData⟩]
        let nextTrue := tRetryAggregateLinear t pairAttempts target remaining (position + 1)
        let nextFalse := tRetryAggregateLinear t pairAttempts target remaining (position - 1)
        have hvalue := tSupplyAggregateLinear_value t nextTrue nextFalse
          pairAttempts ledger history data
        have hflat :
            rawAggregate ((tSupply t pairAttempts ledger history data).flatMap continuation) =
              tSupplyAggregateValue nextTrue nextFalse (tSupply t pairAttempts ledger history data) := by
          induction tSupply t pairAttempts ledger history data with
          | nil => simp [tSupplyAggregateValue, rawAggregate]
          | cons supplied outcomes ihout =>
              cases supplied with
              | accepted suppliedLedger suppliedHistory suppliedData phaseResource =>
                  rw [List.flatMap_cons, rawAggregate_append, rawAggregate_append,
                    ← ih (position + 1) suppliedLedger (true :: suppliedHistory)
                      (phaseBranchRaw phaseResource suppliedData true),
                    ← ih (position - 1) suppliedLedger (false :: suppliedHistory)
                      (phaseBranchRaw phaseResource suppliedData false), ihout]
                  simp [continuation, nextTrue, nextFalse, tSupplyAggregateValue]
              | exhausted suppliedLedger suppliedHistory suppliedData =>
                  rw [List.flatMap_cons, rawAggregate_append, ihout]
                  simp [continuation, tSupplyAggregateValue, rawAggregate]
        have hcarrier :
            tSupplyAggregateLinear t pairAttempts nextTrue nextFalse data =
              tSupplyAggregateValue nextTrue nextFalse (tSupply t pairAttempts ledger history data) :=
          hvalue
        rw [tRetryAggregateLinear, if_neg htarget]
        refine (hcarrier.trans hflat.symm).trans ?_
        apply congrArg rawAggregate
        apply congrArg (fun f : BK05TSupplyOutcome → List BK05RawLeaf =>
          (tSupply t pairAttempts ledger history data).flatMap f)
        funext supplied
        cases supplied <;> rfl

/-- The actual unconditioned T retry aggregate changes by at most two source
resource trace distances for each bounded fresh-pair attempt at each of the
literal order-twelve phase sites. -/
theorem _root_.solution
    (t : DensityOperator QubitSpace) (pairAttempts : Nat) (target : ZMod 12)
    (blocks : Nat) (rho : DensityOperator QubitSpace) :
    traceNorm
      (rawAggregate (tActualRawTree t pairAttempts target blocks rho) -
        rawAggregate (tActualRawTree tMagicState pairAttempts target blocks rho)) ≤
      (2 * pairAttempts * 12 * blocks : Real) *
        traceNorm (t.toOperator - tMagicState.toOperator) := by
  change traceNorm
      (rawAggregate
          (tRetry t pairAttempts target (12 * blocks) 0 0 [] rho.toOperator) -
        rawAggregate
          (tRetry tMagicState pairAttempts target (12 * blocks) 0 0 [] rho.toOperator)) ≤ _
  rw [← tRetryAggregateLinear_apply t pairAttempts target (12 * blocks)
      0 0 [] rho.toOperator,
    ← tRetryAggregateLinear_apply tMagicState pairAttempts target (12 * blocks)
      0 0 [] rho.toOperator]
  have hstable := tRetryAggregateLinear_stable t pairAttempts target (12 * blocks)
    0 rho.toOperator rho.positive
  simpa [rho.trace_one, Nat.cast_mul, mul_assoc] using hstable

end QEC.Distillation.AggregateProof
