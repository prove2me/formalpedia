-- Prove2me | Definitions.hex_a8.hex_62.Def_V7_StrictStatements
-- name    : V7_StrictStatements
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T15:12:33.261949+00:00
-- url     : https://prove2.me/theorems/a862ee01-88e7-573f-9c02-32129386d29b
-- title:
--   Strict Statements
-- statement:
--   Definitions and structural lemmas for Strict Statements, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/StrictStatements.lean

import Definitions.hex_50.hex_f9.Def_V7_StrictModel
set_option autoImplicit true
open MeasureTheory
namespace V7
noncomputable def DeterministicFiniteHorizonImpossibilityStatement : Prop :=
  ∀ (p eps : ℝ), 1 < p → 0 < eps →
    ∀ (method : StrictLocalMethod), method.eps = eps →
    ∀ (N : ℕ), 0 < N →
      ∃ affineTrace : StrictTranscript,
        affineTrace.length = N ∧
        StrictRunConsistent method (strictAffineOracle eps method.x0) affineTrace ∧
        ∃ (H L R : ℝ) (oracle : PairOracle 1) (xstar : StrictPoint),
          (∀ obs ∈ affineTrace, obs.point 0 - method.x0 0 < H) ∧
          method.output N affineTrace 0 - method.x0 0 < H ∧
          StrictHardInstance eps method.x0 H L R oracle xstar ∧
          StrictRunConsistent method oracle affineTrace ∧
          StrictAllFirstNQueriesFail eps oracle affineTrace N ∧
          StrictFiniteOutputFails method oracle affineTrace N
noncomputable def RandomizedFiniteHorizonImpossibilityStatement : Prop :=
  ∀ (p eps : ℝ), 1 < p → 0 < eps →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (method : RandomizedStrictLocalMethod Ω) (x0 : StrictPoint),
      (∀ ω, (method ω).eps = eps ∧ (method ω).x0 = x0) →
      ∀ (N : ℕ) (delta : ℝ), 0 < N → 0 < delta → delta < 1 →
        ∃ affineTraces : Ω → StrictTranscript,
          (∀ ω, (affineTraces ω).length = N ∧
            StrictRunConsistent (method ω) (strictAffineOracle eps x0) (affineTraces ω)) ∧
          ∃ (H L R : ℝ) (oracle : PairOracle 1) (xstar : StrictPoint),
            StrictHardInstance eps x0 H L R oracle xstar ∧
            ∃ hardTraces : Ω → StrictTranscript,
              (∀ ω, (hardTraces ω).length = N ∧
                StrictRunConsistent (method ω) oracle (hardTraces ω)) ∧
              MeasurableSet {ω | (∀ obs ∈ affineTraces ω,
                  obs.point 0 - x0 0 < H) ∧
                (method ω).output N (affineTraces ω) 0 - x0 0 < H} ∧
              MeasurableSet {ω |
                StrictSuccessThrough (method ω) oracle (hardTraces ω) N} ∧
              ENNReal.ofReal (1 - delta) ≤ μ {ω |
                (∀ obs ∈ affineTraces ω, obs.point 0 - x0 0 < H) ∧
                (method ω).output N (affineTraces ω) 0 - x0 0 < H} ∧
              (∀ ω,
                ((∀ obs ∈ affineTraces ω, obs.point 0 - x0 0 < H) ∧
                  (method ω).output N (affineTraces ω) 0 - x0 0 < H) →
                hardTraces ω = affineTraces ω) ∧
              μ {ω | StrictSuccessThrough (method ω) oracle (hardTraces ω) N} ≤
                ENNReal.ofReal delta
noncomputable def InfiniteWorstCaseExpectedHittingTimeStatement : Prop :=
  ∀ (p eps : ℝ), 1 < p → 0 < eps →
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (method : RandomizedStrictLocalMethod Ω) (x0 : StrictPoint),
      (∀ ω, (method ω).eps = eps ∧ (method ω).x0 = x0) →
      sSup {E : ENNReal |
        ∃ (L R : ℝ) (oracle : PairOracle 1) (xstar : StrictPoint)
          (traces : Ω → ℕ → StrictTranscript),
          StrictNormalizedInstance eps x0 L R oracle xstar ∧
          (∀ ω N, (traces ω N).length = N ∧
            StrictRunConsistent (method ω) oracle (traces ω N)) ∧
          (∀ ω N, traces ω N = (traces ω (N + 1)).take N) ∧
          Measurable (fun ω => strictHittingTime (method ω) oracle (traces ω)) ∧
          E = ∫⁻ ω, strictHittingTime (method ω) oracle (traces ω) ∂μ} = ⊤
noncomputable def OneDimensionalInteriorLpTransferStatement : Prop :=
  ∀ (p : ℝ), 1 < p →
    (∀ x : StrictPoint, lpNorm p x = |x 0|) ∧
    (∀ x : StrictPoint, lpNorm (conjugateExponent p) x = |x 0|)
noncomputable def ScaleIdentificationImpossibilityStatement : Prop :=
  DeterministicFiniteHorizonImpossibilityStatement ∧
  RandomizedFiniteHorizonImpossibilityStatement ∧
  InfiniteWorstCaseExpectedHittingTimeStatement ∧
  OneDimensionalInteriorLpTransferStatement
end V7


