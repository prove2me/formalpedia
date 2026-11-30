-- Prove2me | solution 1 for Function.IsRightContinuous.norm
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T18:25:32.983029+00:00
-- url     : https://prove2.me/submissions/4a806314-94fd-4c2f-8ac8-31751d5875a4

import Theorems.hex_dd.hex_34.Thm_ProbabilityTheory_ClassD_classDL
import Definitions.hex_39.hex_e0.Def_BrownianMotion_Choquet_Debut_F000
import Definitions.hex_3c.hex_c8.Def_BrownianMotion_P2MCompat_Mathlib_Topology_Order_Cadlag_F000
import Mathlib.Analysis.InnerProductSpace.Basic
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

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-! # Locally integrable, class D, class DL

-/


open MeasureTheory Filter Function TopologicalSpace
open scoped ENNReal Topology

namespace MeasureTheory

variable {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [MeasurableSpace ι] [BorelSpace ι] [NormedAddCommGroup E] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {X : ι → Ω → E} {τ : Ω → WithTop ι} {𝓕 : Filtration ι mΩ}

end MeasureTheory

open ProbabilityTheory

variable {ι Ω E : Type*} [NormedAddCommGroup E] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {X : ι → Ω → E}

section Defs

variable [Preorder ι] [Nonempty ι] [MeasurableSpace ι]

end Defs



variable [LinearOrder ι] {𝓕 : Filtration ι mΩ}

theorem solution {ι E : Type*} [TopologicalSpace ι] [PartialOrder ι]
    [SeminormedAddCommGroup E] {X : ι → E} (hX : IsRightContinuous X) :
    IsRightContinuous (fun t ↦ ‖X t‖) := by
  intro t
  have hXt := hX t
  fun_prop
