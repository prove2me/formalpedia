-- Prove2me | Definitions.hex_7a.hex_4b.Def_SourceProof_47c42bc42b223290ff32506c
-- name    : SourceProof_47c42bc42b223290ff32506c
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T03:09:23.080306+00:00
-- url     : https://prove2.me/theorems/7a4b09be-85a7-5b10-88ac-56493032d67e
-- title:
--   Source proof: weights sum predictable Seq Step ae eq
-- statement:
--   This module preserves the source proof of weights sum predictable Seq Step ae eq in the Doob Meyer development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/DoobMeyer.lean#L1349-L1377

import Definitions.hex_97.hex_74.Def_SourceProof_1db8d7749baa865cab8e6e33
import Definitions.hex_0c.hex_c9.Def_SourceProof_415f66805cfc5886b1506eb7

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


theorem _root_.Prove2MeSourceProof.h_47c42bc42b223290ff32506c (hs : Submartingale S 𝓕 P)
    (ha0 : ∀ n, ∀ m < n, (a n).weights m = 0) {t : ι} {k n : ℕ}
    (hk : denseEnum ι k = t) (hkn : k < n) :
    ((a n).weights.sum fun m r ↦ r • predictableSeqStep P S 𝓕 m) t =ᵐ[P]
      S t - ((a n).weights.sum fun m r ↦ r • martingaleSeqStep P S 𝓕 m) t := by
  have hkey : ∀ᵐ ω ∂P, ∀ m, k < m →
      predictableSeqStep P S 𝓕 m t ω = S t ω - martingaleSeqStep P S 𝓕 m t ω :=
    ae_all_iff.2 fun m ↦ by
      by_cases hkm : k < m
      · filter_upwards [_root_.Prove2MeSourceProof.h_1db8d7749baa865cab8e6e33 hs.stronglyAdapted
          hs.integrable (hk ▸ _root_.Prove2MeSourceProof.h_415f66805cfc5886b1506eb7 ι hkm)] with ω hω _
        exact hω
      · exact .of_forall fun ω h ↦ absurd h hkm
  have htotal : ∑ m ∈ (a n).weights.support, (a n).weights m = 1 := by
    simpa [Finsupp.sum] using (a n).total
  filter_upwards [hkey] with ω hω
  simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  have hsum : ∑ m ∈ (a n).weights.support, (a n).weights m * predictableSeqStep P S 𝓕 m t ω
      = ∑ m ∈ (a n).weights.support,
        ((a n).weights m * S t ω - (a n).weights m * martingaleSeqStep P S 𝓕 m t ω) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hnm : n ≤ m := by
      by_contra hlt
      exact (Finsupp.mem_support_iff.1 hm) (ha0 n m (not_le.1 hlt))
    rw [hω m (hkn.trans_le hnm), mul_sub]
  rw [hsum, Finset.sum_sub_distrib, ← Finset.sum_mul, htotal, one_mul]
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


