-- Prove2me | Definitions.hex_a6.hex_71.Def_SourceProof_691c3ea80b6e83c0bb9a74fd
-- name    : SourceProof_691c3ea80b6e83c0bb9a74fd
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T02:49:42.941378+00:00
-- url     : https://prove2.me/theorems/a67199db-391f-4742-80fd-081d923e62f4
-- title:
--   Source proof: predictable Part succ of not is Max
-- statement:
--   This module preserves the source proof of predictable Part succ of not is Max in the Doob Meyer development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/DoobMeyer.lean#L338-L347

import Definitions.hex_ef.hex_b4.Def_BrownianMotion_StochasticIntegral_DoobMeyer_F005

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-! # Doob-Meyer decomposition theorem

-/

@[expose] public section

open MeasureTheory Filter Order ProbabilityTheory Convexity
open scoped NNReal ENNReal Topology

section DenseMesh

end DenseMesh

section Estimate


theorem _root_.Prove2MeSourceProof.h_691c3ea80b6e83c0bb9a74fd {ι Ω E : Type*} [LinearOrder ι]
    [LocallyFiniteOrderBot ι] [SuccOrder ι] {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (S : ι → Ω → E) (𝓕 : Filtration ι mΩ) (P : Measure Ω) {j : ι}
    (hj : ¬ IsMax j) :
    predictablePart S 𝓕 P (succ j) = predictablePart S 𝓕 P j + P[S (succ j) - S j | 𝓕 j] := by
  simp only [_root_.predictablePart]
  rw [Finset.Iio_succ_eq_Iic_of_not_isMax hj, ← Finset.Iio_insert,
    Finset.sum_insert Finset.notMem_Iio_self, add_comm]
section equation5

end equation5

end Estimate

section UniformIntegrability

end UniformIntegrability

-- We define the step extensions of the discrete martingale and predictable parts.
section StepProcesses

end StepProcesses

-- Convergence of convex combinations of the step processes, for generic weights.
section WeightsSumConv

variable {ι Ω : Type*} [TopologicalSpace ι] [SecondCountableTopology ι] [LinearOrder ι]
  [OrderBot ι] [OrderTop ι] [OrderTopology ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {S : ι → Ω → ℝ} {𝓕 : Filtration ι mΩ} {a : ℕ → StdSimplex ℝ ℕ} {M : Ω → ℝ}

variable [IsFiniteMeasure P]

end WeightsSumConv

-- We define the martingale part in the Doob-Meyer decomposition: the càdlàg modification of the
-- martingale of conditional expectations of the `L¹` limit `martingaleLim`.
section MartingalePartLimDef

section

variable {ι Ω : Type*} [TopologicalSpace ι] [SecondCountableTopology ι]
  [MeasurableSpace ι] [LinearOrder ι] [OrderBot ι] [OrderTop ι] [OrderTopology ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {S : ι → Ω → ℝ} {𝓕 : Filtration ι mΩ}

end

end MartingalePartLimDef

-- We define the predictable part in the Doob-Meyer decomposition: the process minus the càdlàg
-- martingale part.
section PredictablePartLimDef

end PredictablePartLimDef

-- We discretize a stopping time from the right along the meshes.
section MeshCeil

variable {ι Ω : Type*} [TopologicalSpace ι] [SecondCountableTopology ι] [LinearOrder ι]
  [OrderBot ι] [OrderTop ι] [OrderTopology ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {S : ι → Ω → ℝ} {𝓕 : Filtration ι mΩ} {τ : Ω → WithTop ι}

end MeshCeil

-- The mesh discretizations make the time index approximable, which gives optional sampling.
section MeshApprox

variable {ι Ω : Type*} [TopologicalSpace ι] [SecondCountableTopology ι] [LinearOrder ι]
  [OrderBot ι] [OrderTop ι] [OrderTopology ι] {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ}

end MeshApprox

-- Convergence of the convex combinations of the predictable parts on the dense set.
section PredictablePartLimConv

end PredictablePartLimConv

-- Helper lemmas about limits of monotone functions.
section MonotoneLim

end MonotoneLim

section PredictablePartLimMono

end PredictablePartLimMono

section PredictableConvexStepPredictable

end PredictableConvexStepPredictable

section PredictablePartIsStronglyPredictable

section StoppedValueIntegrable

variable {ι Ω : Type*} [TopologicalSpace ι] [SecondCountableTopology ι]
  [MeasurableSpace ι] [LinearOrder ι] [OrderBot ι] [OrderTop ι] [OrderTopology ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {S : ι → Ω → ℝ} {𝓕 : Filtration ι mΩ} {τ : Ω → WithTop ι}

end StoppedValueIntegrable

variable {ι Ω : Type*} [TopologicalSpace ι] [SecondCountableTopology ι]
  [MeasurableSpace ι]
  [LinearOrder ι] [OrderBot ι] [OrderTop ι] [OrderTopology ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {S : ι → Ω → ℝ} {𝓕 : Filtration ι mΩ} [𝓕.IsRightContinuous]

end PredictablePartIsStronglyPredictable

section DoobMeyer

end DoobMeyer

variable {ι Ω : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ι → Ω → ℝ} {𝓕 : Filtration ι mΩ}
  [MeasurableSpace ι]

namespace ProbabilityTheory

namespace IsLocalSubmartingale

end IsLocalSubmartingale

end ProbabilityTheory


