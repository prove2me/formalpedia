-- Prove2me | Definitions.hex_0e.hex_1a.Def_SourceProof_a0efff2f96c86ab6d5e385de
-- name    : SourceProof_a0efff2f96c86ab6d5e385de
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T02:45:33.409049+00:00
-- url     : https://prove2.me/theorems/0e1a61c2-97d5-40cb-81b4-84b48f2f3d89
-- title:
--   Source proof: tendsto untop A mesh Ceil
-- statement:
--   This module preserves the source proof of tendsto untop A mesh Ceil in the Doob Meyer development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/DoobMeyer.lean#L1735-L1749

import Definitions.hex_9c.hex_a7.Def_SourceProof_197fc39f8919297a8e28b959
import Definitions.hex_24.hex_e6.Def_SourceProof_24bae4bd0a8e8c3299b82881
import Definitions.hex_bb.hex_7e.Def_SourceProof_26f4966ab1df9844b15938c1
import Definitions.hex_0c.hex_c9.Def_SourceProof_415f66805cfc5886b1506eb7
import Definitions.hex_d2.hex_86.Def_SourceProof_8d6ac50dfc1445f145857f68
import Definitions.hex_b5.hex_19.Def_SourceProof_b70cb379f2154f6c90ab24c2
import Definitions.hex_c2.hex_e3.Def_SourceProof_cf859487ad336c55e3dfe40a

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


theorem _root_.Prove2MeSourceProof.h_a0efff2f96c86ab6d5e385de {ω : Ω} (hτ : τ ω ≠ ⊤) :
    Tendsto (fun n ↦ (meshCeil n τ ω).untopA) atTop (𝓝[≥] (τ ω).untopA) := by
  obtain ⟨t₀, ht₀⟩ := WithTop.ne_top_iff_exists.1 hτ
  have hle (n : ℕ) : t₀ ≤ (meshCeil n τ ω).untopA :=
    (WithTop.le_untopA_iff (_root_.Prove2MeSourceProof.h_24bae4bd0a8e8c3299b82881 n hτ)).2 (ht₀.le.trans (_root_.Prove2MeSourceProof.h_8d6ac50dfc1445f145857f68 n ω))
  rw [← ht₀, _root_.Prove2MeSourceProof.h_26f4966ab1df9844b15938c1, tendsto_nhdsWithin_iff]
  refine ⟨tendsto_order.2 ⟨fun a ha ↦ Eventually.of_forall fun n ↦ ha.trans_le (hle n),
    fun b hb ↦ ?_⟩, Eventually.of_forall fun n ↦ hle n⟩
  obtain ⟨d, hd_mem, hd₁, hd₂⟩ := _root_.Prove2MeSourceProof.h_b70cb379f2154f6c90ab24c2 hb
  obtain ⟨k, hk⟩ := _root_.Prove2MeSourceProof.h_cf859487ad336c55e3dfe40a ι hd_mem
  filter_upwards [eventually_gt_atTop k] with n hn
  have hceil : meshCeil n τ ω ≤ (d : WithTop ι) :=
    _root_.Prove2MeSourceProof.h_197fc39f8919297a8e28b959 (hk ▸ _root_.Prove2MeSourceProof.h_415f66805cfc5886b1506eb7 ι hn) (ht₀ ▸ WithTop.coe_le_coe.2 hd₁)
  exact ((WithTop.untopA_le_iff (_root_.Prove2MeSourceProof.h_24bae4bd0a8e8c3299b82881 n hτ)).2 hceil).trans_lt hd₂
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


