-- Prove2me | solution 1 for QEC.Distillation.hActualRawTree_leaf_raw_positive
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:25:25.429157+00:00
-- url     : https://prove2.me/submissions/d3388c09-8aa3-4f9d-b633-4eb2e3092a6f

import Theorems.hex_f7.hex_55.Thm_QEC_Semantics_ThermalEncoding_tensorMap_positive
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
private theorem rt_injectedInputRaw_positive (data resource : Operator QubitSpace)
    (hdata : LinearMap.IsPositive data) (hresource : LinearMap.IsPositive resource) :
    LinearMap.IsPositive (injectedInputRaw data resource) := by
  unfold injectedInputRaw
  apply TwoQubit.tensorRegisterTransport.isPositive_conjOperator
  exact ThermalEncoding.tensorMap_positive data resource hdata hresource

private theorem rt_phaseBranchRaw_positive (resource data : Operator QubitSpace)
    (hresource : LinearMap.IsPositive resource) (hdata : LinearMap.IsPositive data)
    (coin : Bool) :
    LinearMap.IsPositive (phaseBranchRaw resource data coin) := by
  unfold phaseBranchRaw
  apply oneShotPostprocess.map_positive
  apply zzMeasurement.instrument.branchOperator_positive
  exact rt_injectedInputRaw_positive data resource hdata hresource

private theorem rt_hPhaseRaw_positive (h : DensityOperator QubitSpace) :
    LinearMap.IsPositive (hPhaseRaw h) := by
  unfold hPhaseRaw
  exact hResourceTransport.isPositive_conjOperator h.positive

private theorem rt_hStepRaw_positive (h : DensityOperator QubitSpace) (coin : Bool)
    (data : Operator QubitSpace) (hdata : LinearMap.IsPositive data) :
    LinearMap.IsPositive (hStepRaw h coin data) := by
  exact rt_phaseBranchRaw_positive (hPhaseRaw h) data (rt_hPhaseRaw_positive h) hdata coin

private theorem rt_hRetry_leaf_raw_positive {q : Nat}
    (h : DensityOperator QubitSpace) (target : ZMod q) (remaining : Nat) :
    ∀ (position : ZMod q) (ledger : ResourceLedger BK05ResourceToken)
      (history : List Bool) (data : Operator QubitSpace),
      LinearMap.IsPositive data → ∀ leaf,
        leaf ∈ hRetry h target remaining position ledger history data →
          LinearMap.IsPositive leaf.raw := by
  induction remaining with
  | zero =>
      intro position ledger history data hdata leaf hmem
      by_cases htarget : position = target
      · simp [hRetry, htarget] at hmem
        subst leaf
        exact hdata
      · simp [hRetry, htarget] at hmem
        subst leaf
        exact hdata
  | succ remaining ih =>
      intro position ledger history data hdata leaf hmem
      by_cases htarget : position = target
      · simp [hRetry, htarget] at hmem
        subst leaf
        exact hdata
      · rw [hRetry, if_neg htarget] at hmem
        rcases List.mem_append.mp hmem with hleft | hright
        · exact ih (position + 1) (ledger + {.h}) (true :: history)
            (hStepRaw h true data) (rt_hStepRaw_positive h true data hdata) leaf hleft
        · exact ih (position - 1) (ledger + {.h}) (false :: history)
            (hStepRaw h false data) (rt_hStepRaw_positive h false data hdata) leaf hright

theorem solution
    (h : DensityOperator QubitSpace) (target : ZMod 8) (blocks : Nat)
    (rho : DensityOperator QubitSpace) (leaf : BK05RawLeaf)
    (hmem : leaf ∈ hActualRawTree h target blocks rho) :
    LinearMap.IsPositive leaf.raw := by
  exact rt_hRetry_leaf_raw_positive h target (8 * blocks) 0 0 [] rho.toOperator
    rho.positive leaf (by simpa [hActualRawTree] using hmem)
