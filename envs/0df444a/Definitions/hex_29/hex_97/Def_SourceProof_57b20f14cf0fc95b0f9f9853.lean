-- Prove2me | Definitions.hex_29.hex_97.Def_SourceProof_57b20f14cf0fc95b0f9f9853
-- name    : SourceProof_57b20f14cf0fc95b0f9f9853
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T02:07:31.353664+00:00
-- url     : https://prove2.me/theorems/29976d27-5c5f-4432-991b-0a577ccf102c
-- title:
--   Source proof: measure exists norm gt le
-- statement:
--   This module preserves the source proof of measure exists norm gt le in the Cadlag Modification Banach development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Quasimartingale/CadlagModificationBanach.lean#L102-L123

import Definitions.hex_07.hex_3b.Def_SourceProof_025f0ac17d2e2e5a531c8a97
import Definitions.hex_b1.hex_ec.Def_SourceProof_242719ac9086c0fc8478486e
import Definitions.hex_59.hex_a8.Def_SourceProof_754ddc94cf4858bb28e7c896
import Definitions.hex_17.hex_da.Def_SourceProof_98b13cfd65b58586aa6d2f43_BM8fd8dc52
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.Piecewise
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.WithDensityFinite
import Mathlib.MeasureTheory.SetSemiring
import Mathlib.Probability.Martingale.OptionalSampling
import Mathlib.Probability.Process.Filtration
import Mathlib.Topology.Bases
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Separation.Regular

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-! # Càdlàg modification of martingales with values in a Banach space

We extend the construction of the càdlàg modification of a real quasimartingale (see the file
`BrownianMotion.StochasticIntegral.Quasimartingale.CadlagModification`) to martingales with values
in a Banach space `E`, which is not assumed to be separable.

## Main definitions

* `rightContModif X`: the right-continuous modification of `X`. It is strongly adapted if
  the filtration is right-continuous.
* `cadlagModif X`: the càdlàg modification of `X`. It is strongly adapted if the filtration
  is right-continuous and complete.

Those two processes are `rightContModifOf R X` and `cadlagModifOf R X` for the regularity family
`R = vectorRegularitySet (regularityTimes ι) X` (see `isRegularityFamily_vectorRegularitySet`).
The properties of the modifications which do not depend on the way the regularity family is built
are proved in the file `CadlagModification`.

## Main statements

* `isCadlag_cadlagModif`: the paths of `cadlagModif X` are càdlàg.
* `Martingale.rightContModif_ae_eq`, `Martingale.cadlagModif_ae_eq`: for a martingale
  `X` with respect to a right-continuous filtration, these processes are modifications of `X`.
* `Martingale.exists_isCadlag_modification`: a martingale with values in a Banach space, with
  respect to a right-continuous and complete filtration, has a modification which is a martingale
  with càdlàg paths.

-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

section Pathwise

variable {α E : Type*} [NormedAddCommGroup E]

end Pathwise

namespace ProbabilityTheory

variable {ι Ω E : Type*} [LinearOrder ι] [NormedAddCommGroup E]
  {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ} {μ : Measure Ω}
  {X : ι → Ω → E} {T : Set ι}

section TotallyBounded

variable [NormedSpace ℝ E] [CompleteSpace E]

variable [OrderBot ι]


theorem _root_.Prove2MeSourceProof.h_57b20f14cf0fc95b0f9f9853 [IsFiniteMeasure μ] {N : ι → Ω → E} (hN : Martingale N 𝓕 μ)
    (hT : T.Countable) (d : ι) {ε : ℝ} (hε : 0 < ε) :
    μ {ω | ∃ s ∈ T ∩ Set.Iic d, ε < ‖N s ω‖} ≤ ENNReal.ofReal (8 * (∫ ω, ‖N d ω‖ ∂μ) / ε) := by
  have hZ : Submartingale (fun t ω ↦ ‖N t ω‖) 𝓕 μ := (_root_.Prove2MeSourceProof.h_242719ac9086c0fc8478486e (hX := hN))
  have h := _root_.Prove2MeSourceProof.h_98b13cfd65b58586aa6d2f43 (_root_.Prove2MeSourceProof.h_754ddc94cf4858bb28e7c896 (hX := hZ)) hε hT (t := d)
  simp only [abs_norm] at h
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  have h_var : ProbabilityTheory.variationBound (fun t ω ↦ ‖N t ω‖) 𝓕 μ d
      ≤ ∫ ω, ‖N d ω‖ ∂μ - ∫ ω, ‖N ⊥ ω‖ ∂μ := by
    have : Nonempty (ProbabilityTheory.ElementaryPredictableSet 𝓕) := ⟨.empty 𝓕⟩
    exact ciSup_le fun S ↦ (_root_.Prove2MeSourceProof.h_025f0ac17d2e2e5a531c8a97 (hX := hZ)) S d
  have h_bot : ∫ ω, ‖N ⊥ ω‖ ∂μ ≤ ∫ ω, ‖N d ω‖ ∂μ := by
    simpa using hZ.setIntegral_le (bot_le : ⊥ ≤ d) MeasurableSet.univ
  have h_sub : ∫ ω, |‖N d ω‖ - ‖N ⊥ ω‖| ∂μ ≤ ∫ ω, ‖N d ω‖ ∂μ + ∫ ω, ‖N ⊥ ω‖ ∂μ := by
    rw [← integral_add (hZ.integrable d) (hZ.integrable ⊥)]
    refine integral_mono ((hZ.integrable d).sub (hZ.integrable ⊥)).abs
      ((hZ.integrable d).add (hZ.integrable ⊥)) fun ω ↦ ?_
    simp only [abs_le]
    constructor <;> linarith [norm_nonneg (N d ω), norm_nonneg (N ⊥ ω)]
  have h_nonneg : 0 ≤ ∫ ω, ‖N ⊥ ω‖ ∂μ := integral_nonneg fun _ ↦ norm_nonneg _
  exact div_le_div_of_nonneg_right (by linarith) hε.le
end TotallyBounded

section RegularitySet

section OrderBot

variable [NormedSpace ℝ E] [CompleteSpace E] [OrderBot ι]

end OrderBot

variable [TopologicalSpace ι]

section Limits

variable [CompleteSpace E] [OrderTopology ι] {x d : ι} {ω : Ω}

end Limits

end RegularitySet

/-! ## Right-continuous and càdlàg modifications

The modifications are the processes `rightContModifOf` and `cadlagModifOf` for the regularity family
`vectorRegularitySet (regularityTimes ι) X`. For a martingale `X` with values in a Banach space,
* `rightContModif X` is right-continuous, and has left limits almost everywhere
* `cadlagModif X` is càdlàg
* if the filtration is right-continuous, then `rightContModif X` is strongly adapted and both
  processes are modifications of `X`
* if the filtration is right-continuous and complete, then `cadlagModif X` is strongly
  adapted, hence a martingale.

-/

section Modification

variable [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]

variable [CompleteSpace E]

variable [NormedSpace ℝ E] [OrderBot ι] [IsFiniteMeasure μ]

end Modification

end ProbabilityTheory


