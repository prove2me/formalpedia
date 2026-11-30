-- Prove2me | Definitions.hex_33.hex_aa.Def_SourceProof_04e4554c9082a4b4a6868b7c
-- name    : SourceProof_04e4554c9082a4b4a6868b7c
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T03:01:15.214442+00:00
-- url     : https://prove2.me/theorems/33aa7c0d-c881-520c-b60d-da9081cae054
-- title:
--   Source proof: tendsto e Lp Norm weights sum martingale Seq Step
-- statement:
--   This module preserves the source proof of tendsto e Lp Norm weights sum martingale Seq Step in the Doob Meyer development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/DoobMeyer.lean#L1319-L1345

import Definitions.hex_9c.hex_81.Def_BrownianMotion_StochasticIntegral_DoobMeyer_F012
import Definitions.hex_68.hex_50.Def_SourceProof_774e9213b0ebab5a64842ece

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


theorem _root_.Prove2MeSourceProof.h_04e4554c9082a4b4a6868b7c (hs : Submartingale S 𝓕 P)
    (hM : Integrable M P)
    (ha : Tendsto (fun n ↦ eLpNorm
      ((a n).weights.sum (fun m r ↦ r • martingaleSeqTop S 𝓕 P m) - M) 1 P) atTop (𝓝 0))
    (t : ι) :
    Tendsto (fun n ↦ eLpNorm
      (((a n).weights.sum fun m r ↦ r • martingaleSeqStep P S 𝓕 m) t - P[M | 𝓕 t]) 1 P)
      atTop (𝓝 0) := by
  have hint (m : ℕ) : Integrable (martingaleSeqTop S 𝓕 P m) P :=
    _root_.Prove2MeSourceProof.h_774e9213b0ebab5a64842ece 𝓕 (hs.integrable ⊤) m
  have hae (n : ℕ) :
      ((a n).weights.sum fun m r ↦ r • martingaleSeqStep P S 𝓕 m) t - P[M | 𝓕 t] =ᵐ[P]
        P[(a n).weights.sum (fun m r ↦ r • martingaleSeqTop S 𝓕 P m) - M | 𝓕 t] := by
    have h1 : ((a n).weights.sum fun m r ↦ r • martingaleSeqStep P S 𝓕 m) t =ᵐ[P]
        P[(a n).weights.sum (fun m r ↦ r • martingaleSeqTop S 𝓕 P m) | 𝓕 t] := by
      simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, martingaleSeqStep]
      refine ((condExp_finsetSum (fun m _ ↦ (hint m).smul _) _).trans ?_).symm
      exact eventuallyEq_sum fun m _ ↦ condExp_smul _ _ _
    refine (h1.sub (EventuallyEq.refl _ (P[M | 𝓕 t]))).trans ?_
    exact (condExp_sub (integrable_finsetSum' _ fun m _ ↦ (hint m).smul _) hM _).symm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ha (fun _ ↦ zero_le)
    fun n ↦ ?_
  rw [eLpNorm_congr_ae (hae n)]
  exact eLpNorm_condExp_le_eLpNorm _ le_rfl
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


