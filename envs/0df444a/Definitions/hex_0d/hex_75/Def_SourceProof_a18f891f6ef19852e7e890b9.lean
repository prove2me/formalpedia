-- Prove2me | Definitions.hex_0d.hex_75.Def_SourceProof_a18f891f6ef19852e7e890b9
-- name    : SourceProof_a18f891f6ef19852e7e890b9
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T03:18:43.33466+00:00
-- url     : https://prove2.me/theorems/0d75525b-a0cd-47bf-8172-5e702204d823
-- title:
--   Source proof: exists strict Mono ae tendsto weights sum predictable Seq Step
-- statement:
--   This module preserves the source proof of exists strict Mono ae tendsto weights sum predictable Seq Step in the Doob Meyer development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/DoobMeyer.lean#L1400-L1421

import Definitions.hex_9c.hex_81.Def_BrownianMotion_StochasticIntegral_DoobMeyer_F012
import Definitions.hex_f6.hex_c8.Def_SourceProof_4b174e62246aba08142cbaad
import Definitions.hex_de.hex_07.Def_SourceProof_b6a5c93fd2760cc59fcedba3
import Definitions.hex_a6.hex_31.Def_SourceProof_b8bb6148b1184f9027650362
import Definitions.hex_fd.hex_96.Def_SourceProof_ce83270758d20e42d9cf0ee2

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


theorem _root_.Prove2MeSourceProof.h_a18f891f6ef19852e7e890b9 (hs : Submartingale S 𝓕 P)
    (hM : Integrable M P) (ha0 : ∀ n, ∀ m < n, (a n).weights m = 0)
    (ha : Tendsto (fun n ↦ eLpNorm
      ((a n).weights.sum (fun m r ↦ r • martingaleSeqTop S 𝓕 P m) - M) 1 P) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ω ∂P, ∀ t ∈ denseSet ι,
      Tendsto (fun n ↦ ((a (φ n)).weights.sum fun m r ↦ r • predictableSeqStep P S 𝓕 m) t ω)
        atTop (𝓝 (S t ω - P[M | 𝓕 t] ω)) := by
  have : Countable (denseSet ι) := (_root_.Prove2MeSourceProof.h_ce83270758d20e42d9cf0ee2 ι).to_subtype
  have h_meas (t : denseSet ι) : TendstoInMeasure P
      (fun n ↦ ((a n).weights.sum fun m r ↦ r • predictableSeqStep P S 𝓕 m) t) atTop
      (S t - P[M | 𝓕 t]) :=
    tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero
      (fun n ↦ ((_root_.Prove2MeSourceProof.h_b8bb6148b1184f9027650362 P S 𝓕 (a n).weights t).mono
        (𝓕.le t)).aestronglyMeasurable)
      ((hs.integrable t).sub integrable_condExp).aestronglyMeasurable
      (_root_.Prove2MeSourceProof.h_b6a5c93fd2760cc59fcedba3 hs hM ha0 ha t.2)
  obtain ⟨φ, hφ, h⟩ := _root_.Prove2MeSourceProof.h_4b174e62246aba08142cbaad h_meas
  refine ⟨φ, hφ, ?_⟩
  filter_upwards [h] with ω hω t ht
  exact hω ⟨t, ht⟩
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


