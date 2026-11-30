-- Prove2me | Definitions.hex_3f.hex_fa.Def_SourceProof_369d2acfc62fbfcad945b31a
-- name    : SourceProof_369d2acfc62fbfcad945b31a
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T02:11:37.557549+00:00
-- url     : https://prove2.me/theorems/3ffa2683-f8af-591e-8110-aec3651457dd
-- title:
--   Source proof: ae totally Bounded image
-- statement:
--   This module preserves the source proof of ae totally Bounded image in the Cadlag Modification Banach development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Quasimartingale/CadlagModificationBanach.lean#L125-L198

import Definitions.hex_03.hex_b4.Def_SourceProof_2ecf431b184f51585d1fc836
import Definitions.hex_29.hex_97.Def_SourceProof_57b20f14cf0fc95b0f9f9853
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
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
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.WithDensityFinite
import Mathlib.MeasureTheory.SetSemiring
import Mathlib.Order.CompletePartialOrder
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Martingale.OptionalSampling
import Mathlib.Probability.Martingale.Upcrossing
import Mathlib.Probability.Notation
import Mathlib.Probability.Process.Adapted
import Mathlib.Probability.Process.Filtration
import Mathlib.Probability.Process.Predictable
import Mathlib.Probability.Process.Stopping
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Bases
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.LeftRightLim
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


theorem _root_.Prove2MeSourceProof.h_369d2acfc62fbfcad945b31a [IsFiniteMeasure μ] (hX : Martingale X 𝓕 μ)
    (hT : T.Countable) (d : ι) :
    ∀ᵐ ω ∂μ, TotallyBounded ((X · ω) '' (T ∩ Set.Iic d)) := by
  -- it suffices to show that the path is a.s. at distance at most `1 / (k + 1)` of a compact set
  suffices h : ∀ k : ℕ, ∀ᵐ ω ∂μ, ∃ K : Set E, IsCompact K ∧
      ∀ t ∈ T ∩ Set.Iic d, ∃ z ∈ K, ‖X t ω - z‖ ≤ 1 / (k + 1 : ℝ) by
    filter_upwards [ae_all_iff.2 h] with ω hω
    refine Metric.totallyBounded_iff.2 fun ε hε ↦ ?_
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
    obtain ⟨K, hK, hKω⟩ := hω k
    obtain ⟨c, -, hc_fin, hKc⟩ := hK.finite_cover_balls (half_pos hε)
    refine ⟨c, hc_fin, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨z, hzK, hz⟩ := hKω t ht
    obtain ⟨y, hyc, hy⟩ : ∃ y ∈ c, z ∈ Metric.ball y (ε / 2) := by simpa using hKc hzK
    simp only [Set.mem_iUnion, Metric.mem_ball, exists_prop]
    refine ⟨y, hyc, ?_⟩
    calc dist (X t ω) y ≤ dist (X t ω) z + dist z y := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := by
      rw [dist_eq_norm]
      exact add_lt_add (hz.trans_lt hk) hy
    _ = ε := add_halves ε
  intro k
  set ε : ℝ := 1 / (k + 1)
  have hε : 0 < ε := by positivity
  rw [ae_iff]
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_) zero_le
  rw [zero_add]
  -- approximate `X d` in `L¹` by a simple function `ξ`
  have hδε : ENNReal.ofReal (δ * ε / 8) ≠ 0 := by
    simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    positivity
  obtain ⟨ξ, hξ, -⟩ := (memLp_one_iff_integrable.2
    (hX.integrable d)).exists_simpleFunc_eLpNorm_sub_lt ENNReal.one_ne_top hδε
  have hξ_int : Integrable ξ μ := ξ.integrable_of_isFiniteMeasure
  -- the conditional expectations of `ξ` take values in a compact set `K`
  obtain ⟨K, hK, hKξ⟩ := _root_.Prove2MeSourceProof.h_2ecf431b184f51585d1fc836 (μ := μ) ξ
  -- the martingale `N t = μ[X d - ξ | 𝓕 t]` is uniformly small with high probability
  let N : ι → Ω → E := fun t ↦ μ[X d - ξ | 𝓕 t]
  have hN : Martingale N 𝓕 μ := martingale_condExp _ 𝓕 μ
  have h_ae : ∀ᵐ ω ∂μ, ∀ t ∈ T ∩ Set.Iic d,
      (μ[ξ | 𝓕 t]) ω ∈ K ∧ X t ω - (μ[ξ | 𝓕 t]) ω = N t ω := by
    rw [ae_ball_iff (hT.mono Set.inter_subset_left)]
    intro t ht
    have h1 : N t =ᵐ[μ] μ[X d | 𝓕 t] - μ[ξ | 𝓕 t] := condExp_sub (hX.integrable d) hξ_int _
    filter_upwards [hKξ (𝓕 t) (𝓕.le t), h1, hX.condExp_ae_eq ht.2] with ω h2 h3 h4
    refine ⟨h2, ?_⟩
    rw [h3, Pi.sub_apply, h4]
  have h_int : ∫ ω, ‖N d ω‖ ∂μ ≤ δ * ε / 8 := by
    refine (integral_norm_condExp_le _).trans ?_
    rw [integral_norm_eq_lintegral_enorm ((hX.integrable d).sub hξ_int).aestronglyMeasurable,
      ← eLpNorm_one_eq_lintegral_enorm]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hξ.le
  calc μ {ω | ¬ ∃ K : Set E, IsCompact K ∧ ∀ t ∈ T ∩ Set.Iic d, ∃ z ∈ K, ‖X t ω - z‖ ≤ ε}
  _ ≤ μ ({ω | ∃ s ∈ T ∩ Set.Iic d, ε < ‖N s ω‖} ∪ {ω | ¬ ∀ t ∈ T ∩ Set.Iic d,
        (μ[ξ | 𝓕 t]) ω ∈ K ∧ X t ω - (μ[ξ | 𝓕 t]) ω = N t ω}) := by
    refine measure_mono fun ω hω ↦ ?_
    by_contra hω'
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_and, not_lt,
      not_not] at hω'
    refine hω ⟨K, hK, fun t ht ↦ ⟨_, (hω'.2 t ht).1, ?_⟩⟩
    rw [(hω'.2 t ht).2]
    exact hω'.1 t ht
  _ ≤ μ {ω | ∃ s ∈ T ∩ Set.Iic d, ε < ‖N s ω‖} := by
    refine (measure_union_le _ _).trans ?_
    rw [ae_iff.1 h_ae, add_zero]
  _ ≤ ENNReal.ofReal (8 * (∫ ω, ‖N d ω‖ ∂μ) / ε) := _root_.Prove2MeSourceProof.h_57b20f14cf0fc95b0f9f9853 hN hT d hε
  _ ≤ δ := by
    rw [← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_le_iff₀ hε]
    linarith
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


