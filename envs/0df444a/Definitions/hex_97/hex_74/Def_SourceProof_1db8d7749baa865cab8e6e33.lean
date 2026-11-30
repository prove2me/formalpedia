-- Prove2me | Definitions.hex_97.hex_74.Def_SourceProof_1db8d7749baa865cab8e6e33
-- name    : SourceProof_1db8d7749baa865cab8e6e33
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T03:05:37.850858+00:00
-- url     : https://prove2.me/theorems/97746eee-3055-484e-b2e4-3e438f06aaf7
-- title:
--   Source proof: predictable Seq Step ae eq sub martingale Seq Step
-- statement:
--   This module preserves the source proof of predictable Seq Step ae eq sub martingale Seq Step in the Doob Meyer development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/DoobMeyer.lean#L1238-L1263

import Definitions.hex_9c.hex_81.Def_BrownianMotion_StochasticIntegral_DoobMeyer_F012
import Definitions.hex_87.hex_34.Def_SourceProof_7b7cb58b870901c9e01879a6
import Definitions.hex_fd.hex_4f.Def_SourceProof_7c2f1aa20e5ecbfbcae78239
import Definitions.hex_c5.hex_c4.Def_SourceProof_7e55aba269f0141c23dafa5a
import Definitions.hex_73.hex_c2.Def_SourceProof_80f9575c9e2b2adf04cb2f96
import Definitions.hex_9b.hex_ff.Def_SourceProof_c2b2a17a622d31abc2f1ba99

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


theorem _root_.Prove2MeSourceProof.h_1db8d7749baa865cab8e6e33 {ι Ω : Type*} [TopologicalSpace ι]
    [SecondCountableTopology ι] [LinearOrder ι] [OrderBot ι] [OrderTop ι] [OrderTopology ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {S : ι → Ω → ℝ} {𝓕 : Filtration ι mΩ}
    [SigmaFiniteFiltration P 𝓕] (hS_adapted : StronglyAdapted 𝓕 S)
    (hS_int : ∀ t, Integrable (S t) P) {n : ℕ} {t : ι} (ht : t ∈ mesh ι n) :
    predictableSeqStep P S 𝓕 n t =ᵐ[P] S t - martingaleSeqStep P S 𝓕 n t := by
  have hkey : martingalePart (S ∘ Subtype.val) (meshFiltration 𝓕 n) P ⟨t, ht⟩
      =ᵐ[P] martingaleSeqStep P S 𝓕 n t :=
    ((_root_.Prove2MeSourceProof.h_80f9575c9e2b2adf04cb2f96 hS_adapted hS_int n).condExp_ae_eq
      (le_top (a := (⟨t, ht⟩ : mesh ι n)))).symm
  filter_upwards [hkey] with ω hω
  calc predictableSeqStep P S 𝓕 n t ω
      = predictablePart (S ∘ Subtype.val) (meshFiltration 𝓕 n) P ⟨t, ht⟩ ω := by
        rcases eq_or_ne (⟨t, ht⟩ : mesh ι n) ⊥ with h | h
        · have hu : t = ⊥ := by simpa using congrArg Subtype.val h
          rw [h, hu]
          simp [predictableSeqStep, meshPredIoc]
        · rw [_root_.Prove2MeSourceProof.h_c2b2a17a622d31abc2f1ba99
            ⟨Subtype.coe_lt_coe.2 (pred_lt_iff_ne_bot.2 h), le_rfl⟩]
    _ = S t ω - martingalePart (S ∘ Subtype.val) (meshFiltration 𝓕 n) P ⟨t, ht⟩ ω :=
        eq_sub_of_add_eq' (congrFun (congrFun
          (_root_.Prove2MeSourceProof.h_7b7cb58b870901c9e01879a6 (S ∘ Subtype.val) (meshFiltration 𝓕 n) P) _) ω)
    _ = (S t - martingaleSeqStep P S 𝓕 n t) ω := by rw [hω, Pi.sub_apply]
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


