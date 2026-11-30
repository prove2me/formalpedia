-- Prove2me | Definitions.hex_78.hex_e3.Def_SourceProof_baf16763936183ab00c2ab4a
-- name    : SourceProof_baf16763936183ab00c2ab4a
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T02:57:42.799659+00:00
-- url     : https://prove2.me/theorems/78e3d910-e502-49fc-874c-2a79dc40fda2
-- title:
--   Source proof: is Stopping Time tau Mesh Lift
-- statement:
--   This module preserves the source proof of is Stopping Time tau Mesh Lift in the Doob Meyer development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/DoobMeyer.lean#L887-L905

import Definitions.hex_ba.hex_00.Def_BrownianMotion_StochasticIntegral_DoobMeyer_F010
import Definitions.hex_35.hex_a3.Def_SourceProof_14fd48e30f2be301cd6835f7
import Definitions.hex_c5.hex_c4.Def_SourceProof_7e55aba269f0141c23dafa5a
import Definitions.hex_ba.hex_e5.Def_SourceProof_a96b4a811dd32214c795ee24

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


theorem _root_.Prove2MeSourceProof.h_baf16763936183ab00c2ab4a {ι Ω : Type*} [TopologicalSpace ι] [SecondCountableTopology ι]
    [LinearOrder ι] [OrderBot ι] [OrderTop ι] [OrderTopology ι] {mΩ : MeasurableSpace Ω}
    (S : ι → Ω → ℝ) (𝓕 : Filtration ι mΩ) (P : Measure Ω) (n : ℕ) (c : ℝ) :
    IsStoppingTime 𝓕 (tauMeshLift S 𝓕 P n c) := by
  intro s
  set T : Finset (mesh ι n) := Finset.univ.filter (fun u ↦ u ≤ s)
  have hTne : T.Nonempty := ⟨⊥, by simp [T]⟩
  set u : mesh ι n := T.max' hTne
  have hu_mem : u ∈ T := T.max'_mem hTne
  have hu_le_s : (u : ι) ≤ s := by simpa [T] using hu_mem
  have hequiv (v : mesh ι n) : (v : ι) ≤ s ↔ v ≤ u :=
    ⟨fun hv ↦ T.le_max' v (by simp [T, hv]), fun hv ↦ le_trans hv hu_le_s⟩
  suffices h : {ω | tauMeshLift S 𝓕 P n c ω ≤ s} = {ω | tauMesh S 𝓕 P n c ω ≤ u} by
    rw [h]; exact (𝓕.mono hu_le_s) _ (_root_.Prove2MeSourceProof.h_a96b4a811dd32214c795ee24 S 𝓕 P n c u)
  ext ω
  simp only [Set.mem_ofPred_eq, tauMeshLift]
  rw [WithTop.coe_le_coe, hequiv]
  exact WithTop.untopA_le_iff (_root_.Prove2MeSourceProof.h_14fd48e30f2be301cd6835f7 S 𝓕 P n c ω)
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


