-- Prove2me | Definitions.hex_72.hex_7c.Def_SourceProof_a2668360e15995cafb98a20d
-- name    : SourceProof_a2668360e15995cafb98a20d
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T02:03:37.394187+00:00
-- url     : https://prove2.me/theorems/727c00dd-b0dd-438c-be40-854f0d311376
-- title:
--   Source proof: strongly Measurable uncurry of is Countably Generated at Top
-- statement:
--   This module preserves the source proof of strongly Measurable uncurry of is Countably Generated at Top in the Class D development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/ClassD.lean#L43-L54

import Definitions.hex_39.hex_e0.Def_BrownianMotion_Choquet_Debut_F000
import Definitions.hex_bb.hex_7e.Def_SourceProof_26f4966ab1df9844b15938c1
import Definitions.hex_93.hex_90.Def_SourceProof_e6f26038d580d08ebcce7bea
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.Piecewise
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Martingale.Centering
import Mathlib.Probability.Martingale.OptionalSampling
import Mathlib.Probability.Process.LocalProperty
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Instances.Discrete
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.LeftRightLim

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-! # Locally integrable, class D, class DL

-/

@[expose] public section

open MeasureTheory Filter Function TopologicalSpace
open scoped ENNReal Topology

namespace MeasureTheory

variable {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [MeasurableSpace ι] [BorelSpace ι] [NormedAddCommGroup E] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {X : ι → Ω → E} {τ : Ω → WithTop ι} {𝓕 : Filtration ι mΩ}

namespace ProgMeasurable
theorem _root_.Prove2MeSourceProof.h_a2668360e15995cafb98a20d
    [IsCountablyGenerated (atTop : Filter ι)] (hX : IsStronglyProgressive 𝓕 X) :
    StronglyMeasurable (uncurry X) := by
  rcases exists_seq_monotone_tendsto_atTop_atTop (α := ι) with ⟨t, -, ht_lim⟩
  refine stronglyMeasurable_of_tendsto atTop
    (fun n ↦ _root_.Prove2MeSourceProof.h_e6f26038d580d08ebcce7bea hX (t n)) ?_
  rw [tendsto_pi_nhds]
  intro ⟨s, ω⟩
  apply tendsto_const_nhds.congr'
  filter_upwards [ht_lim.eventually (Filter.eventually_ge_atTop s)] with n hn
  simp only [uncurry_apply_pair, MeasureTheory.stoppedProcess]
  rw [← WithTop.coe_min, _root_.Prove2MeSourceProof.h_26f4966ab1df9844b15938c1, min_eq_left hn]
end ProgMeasurable

end MeasureTheory

namespace ProbabilityTheory

variable {ι Ω E : Type*} [NormedAddCommGroup E] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {X : ι → Ω → E}

section Defs

variable [Preorder ι] [Nonempty ι] [MeasurableSpace ι]

end Defs

section LinearOrder

variable [LinearOrder ι] {𝓕 : Filtration ι mΩ}

section RightContinuous

variable [OrderBot ι] [MeasurableSpace ι]

variable [TopologicalSpace ι] [SecondCountableTopology ι] [OrderTopology ι]

variable [NormedSpace ℝ E] [CompleteSpace E]

section Order

variable [PseudoMetrizableSpace ι] [BorelSpace ι] [Lattice E]
  [HasSolidNorm E] [IsOrderedAddMonoid E] [IsOrderedModule ℝ E] [IsFiniteMeasure P]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

end Order

end RightContinuous

section ClassDClassDL

variable [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι]
  {τ : Ω → WithTop ι}

end ClassDClassDL

variable {ι β : Type*}

end LinearOrder

section ConditionallyCompleteLinearOrderBot

variable [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [MeasurableSpace ι] [PolishSpace ι] [NoMaxOrder ι] [BorelSpace ι]
  [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ}

end ConditionallyCompleteLinearOrderBot

end ProbabilityTheory


