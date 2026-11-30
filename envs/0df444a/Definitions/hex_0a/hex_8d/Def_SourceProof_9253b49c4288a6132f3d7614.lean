-- Prove2me | Definitions.hex_0a.hex_8d.Def_SourceProof_9253b49c4288a6132f3d7614
-- name    : SourceProof_9253b49c4288a6132f3d7614
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:16:56.175821+00:00
-- url     : https://prove2.me/theorems/0a8d0b70-1bac-4b70-b006-d5f8234eed81
-- title:
--   Source proof: measurable Set totally Bounded image
-- statement:
--   This module preserves the source proof of measurable Set totally Bounded image in the Cadlag Modification Banach development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Quasimartingale/CadlagModificationBanach.lean#L252-L278

import Definitions.hex_e2.hex_84.Def_SourceProof_8ffa10c18e9404a9cebc3995
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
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

end TotallyBounded

section RegularitySet

theorem _root_.Prove2MeSourceProof.h_9253b49c4288a6132f3d7614 (hX : StronglyAdapted 𝓕 X) (hT : T.Countable) (d : ι) :
    MeasurableSet[𝓕 d] {ω | TotallyBounded ((X · ω) '' (T ∩ Set.Iic d))} := by
  have h_eq : {ω | TotallyBounded ((X · ω) '' (T ∩ Set.Iic d))}
      = ⋂ k : ℕ, ⋃ F ∈ {F : Finset ι | ↑F ⊆ T ∩ Set.Iic d}, ⋂ t ∈ T ∩ Set.Iic d, ⋃ s ∈ F,
        {ω | dist (X t ω) (X s ω) < 1 / (k + 1 : ℝ)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, exists_prop]
    refine ⟨fun h k ↦ ?_, fun h ↦ Metric.totallyBounded_iff.2 fun ε hε ↦ ?_⟩
    · obtain ⟨F, hF_sub, hF_fin, hF⟩ := Set.exists_subset_image_finite_and.1
        (Metric.finite_approx_of_totallyBounded h (1 / (k + 1 : ℝ)) (by positivity))
      refine ⟨hF_fin.toFinset, by simpa using hF_sub, fun t ht ↦ ?_⟩
      simpa using hF ⟨t, ht, rfl⟩
    · obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      obtain ⟨F, -, hFk⟩ := h k
      refine ⟨(X · ω) '' F, F.finite_toSet.image _, ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨s, hs, hst⟩ := hFk t ht
      simp only [Set.mem_iUnion, Metric.mem_ball, exists_prop]
      exact ⟨X s ω, ⟨s, hs, rfl⟩, hst.trans hk⟩
  rw [h_eq]
  refine MeasurableSet.iInter fun k ↦ MeasurableSet.biUnion
    (_root_.Prove2MeSourceProof.h_8ffa10c18e9404a9cebc3995 (hT.mono Set.inter_subset_left)) fun F hF ↦
    MeasurableSet.biInter (hT.mono Set.inter_subset_left) fun t ht ↦
    Finset.measurableSet_biUnion _ fun s hs ↦ ?_
  have h1 : StronglyMeasurable[𝓕 d] (X t) := (hX t).mono (𝓕.mono ht.2)
  have h2 : StronglyMeasurable[𝓕 d] (X s) := (hX s).mono (𝓕.mono (hF hs).2)
  exact measurableSet_lt (h1.dist h2).measurable measurable_const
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


