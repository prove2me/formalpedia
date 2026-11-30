-- Prove2me | Definitions.hex_25.hex_d4.Def_SourceProof_f6713407c90c83c3d6514aeb
-- name    : SourceProof_f6713407c90c83c3d6514aeb
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T02:53:23.758619+00:00
-- url     : https://prove2.me/theorems/25d449ce-2787-5fc2-aad0-e0ee9da3f9f9
-- title:
--   Source proof: martingale martingale Part
-- statement:
--   This module preserves the source proof of martingale martingale Part in the Doob Meyer development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/DoobMeyer.lean#L349-L376

import Definitions.hex_cf.hex_0e.Def_BrownianMotion_StochasticIntegral_DoobMeyer_F006
import Definitions.hex_fe.hex_6e.Def_SourceProof_333d36903b4ea84f675d0573
import Definitions.hex_a6.hex_71.Def_SourceProof_691c3ea80b6e83c0bb9a74fd
import Definitions.hex_86.hex_68.Def_SourceProof_739bb07317d4d6ea42efbc63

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


theorem _root_.Prove2MeSourceProof.h_f6713407c90c83c3d6514aeb {ι Ω E : Type*} [LinearOrder ι] [LocallyFiniteOrder ι] [OrderBot ι]
    [SuccOrder ι] {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {S : ι → Ω → E} {𝓕 : Filtration ι mΩ} {P : Measure Ω}
    [SigmaFiniteFiltration P 𝓕] (hS_adapted : StronglyAdapted 𝓕 S)
    (hS_int : ∀ t, Integrable (S t) P) :
    Martingale (martingalePart S 𝓕 P) 𝓕 P := by
  have hM_meas : StronglyAdapted 𝓕 (martingalePart S 𝓕 P) := fun t ↦
    (hS_adapted t).sub (_root_.Prove2MeSourceProof.h_739bb07317d4d6ea42efbc63 S 𝓕 P t)
  have hM_int : ∀ t, Integrable (martingalePart S 𝓕 P t) P := fun t ↦
    (hS_int t).sub (_root_.Prove2MeSourceProof.h_333d36903b4ea84f675d0573 S 𝓕 P t)
  refine ⟨hM_meas, fun i j hij ↦ ?_⟩
  induction hij using Succ.rec with
  | rfl => rw [condExp_of_stronglyMeasurable (𝓕.le i) (hM_meas i) (hM_int i)]
  | succ j hij ih =>
    by_cases hj : IsMax j
    · rwa [hj.succ_eq]
    have h_eq : martingalePart S 𝓕 P (succ j) = martingalePart S 𝓕 P j
        + ((S (succ j) - S j) - P[S (succ j) - S j | 𝓕 j]) := by
      simp only [_root_.martingalePart, Pi.sub_apply, _root_.Prove2MeSourceProof.h_691c3ea80b6e83c0bb9a74fd S 𝓕 P hj]
      abel
    have h_int : Integrable (S (succ j) - S j) P := (hS_int (succ j)).sub (hS_int j)
    have h_tower : P[P[S (succ j) - S j | 𝓕 j] | 𝓕 i] =ᵐ[P] P[S (succ j) - S j | 𝓕 i] :=
      condExp_condExp_of_le (𝓕.mono hij) (𝓕.le j)
    rw [h_eq]
    filter_upwards [condExp_add (hM_int j) (h_int.sub integrable_condExp) (𝓕 i),
      condExp_sub h_int integrable_condExp (𝓕 i), h_tower, ih] with ω h1 h2 h3 h4
    rw [h1, Pi.add_apply, h2, Pi.sub_apply, h3, h4, sub_self, add_zero]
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


