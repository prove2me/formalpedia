-- Prove2me | Definitions.hex_ae.hex_3f.Def_SourceProof_cb00d52c96283682b69dec19
-- name    : SourceProof_cb00d52c96283682b69dec19
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T00:07:05.122753+00:00
-- url     : https://prove2.me/theorems/ae3f8800-dc94-4008-abd7-ac14907bec43
-- title:
--   Source proof: exists tendsto of tendsto norm sub
-- statement:
--   This module preserves the source proof of exists tendsto of tendsto norm sub in the Cadlag Modification Banach development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Quasimartingale/CadlagModificationBanach.lean#L50-L75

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


theorem _root_.Prove2MeSourceProof.h_cb00d52c96283682b69dec19 {l : Filter α} {x : α → E} {K D : Set E}
    (hK : IsCompact K) (hxK : ∀ᶠ a in l, x a ∈ K) (hD : K ⊆ closure D)
    (h : ∀ e ∈ D, ∃ c, Tendsto (fun a ↦ ‖x a - e‖) l (𝓝 c)) :
    ∃ y, Tendsto x l (𝓝 y) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact ⟨0, tendsto_bot⟩
  -- by compactness, `x` has a cluster point `y` along `l`
  obtain ⟨y, hyK, hy⟩ : ∃ y ∈ K, MapClusterPt y l x := hK (le_principal_iff.2 (mem_map.2 hxK))
  refine ⟨y, Metric.tendsto_nhds.2 fun ε hε ↦ ?_⟩
  -- take `e ∈ D` close to `y`: the limit of `‖x a - e‖` is `‖y - e‖`, which is small
  obtain ⟨e, heD, hye⟩ := Metric.mem_closure_iff.1 (hD hyK) (ε / 2) (half_pos hε)
  obtain ⟨c, hc⟩ := h e heD
  have hc_eq : ‖y - e‖ = c := by
    have h1 : MapClusterPt ‖y - e‖ l (fun a ↦ ‖x a - e‖) :=
      hy.continuousAt_comp (f := fun z ↦ ‖z - e‖) (by fun_prop)
    exact eq_of_nhds_neBot (ClusterPt.mono h1 hc)
  have hc_lt : c < ε / 2 := by rwa [← hc_eq, ← dist_eq_norm]
  filter_upwards [hc.eventually (gt_mem_nhds hc_lt)] with a ha
  calc dist (x a) y ≤ dist (x a) e + dist e y := dist_triangle _ _ _
  _ < ε / 2 + ε / 2 := by
    rw [dist_eq_norm, dist_comm e y]
    exact add_lt_add ha hye
  _ = ε := add_halves ε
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


