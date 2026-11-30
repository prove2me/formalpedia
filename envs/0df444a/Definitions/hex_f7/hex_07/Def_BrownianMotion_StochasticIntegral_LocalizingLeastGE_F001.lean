-- Prove2me | Definitions.hex_f7.hex_07.Def_BrownianMotion_StochasticIntegral_LocalizingLeastGE_F001
-- name    : BrownianMotion_StochasticIntegral_LocalizingLeastGE_F001
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:10:00.417672+00:00
-- url     : https://prove2.me/theorems/f707bac4-5ca7-451d-a81d-bacad6e2bf02
-- title:
--   BrownianMotion definitions: Localizing Least GE
-- statement:
--   This module preserves the definitions and supporting declarations in the Localizing Least GE development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/LocalizingLeastGE.lean#L70-L75

import Definitions.hex_a9.hex_fe.Def_BrownianMotion_Auxiliary_Adapted_F000
import Mathlib.MeasureTheory.Constructions.Cylinders
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
import Mathlib.MeasureTheory.MeasurableSpace.Prod
import Mathlib.MeasureTheory.Measure.WithDensityFinite
import Mathlib.MeasureTheory.SetSemiring
import Mathlib.Order.CompletePartialOrder
import Mathlib.Order.CountableSupClosed
import Mathlib.Order.Filter.Bases.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Order.OmegaCompletePartialOrder
import Mathlib.Probability.Martingale.BorelCantelli
import Mathlib.Probability.Process.Filtration
import Mathlib.Probability.Process.LocalProperty
import Mathlib.Probability.Process.Predictable
import Mathlib.Probability.Process.Stopping
import Mathlib.Topology.Compactness.CompactSystem
import Mathlib.Topology.Instances.Discrete
import Mathlib.Topology.Metrizable.Uniformity

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, Yongxi Lin
-/

@[expose] public section

open MeasureTheory Function
open scoped Topology

namespace ProbabilityTheory

variable {Ω E : Type*} [NormedAddCommGroup E] {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- The stopped process at the time when the norm of the process first exceeds a threshold. -/
noncomputable
def stoppedAtNorm {ι : Type*} [ConditionallyCompleteLinearOrderBot ι] (X : ι → Ω → E) (r : ℝ) :
    ι → Ω → E :=
  (stoppedProcess (fun i ↦ {ω | ⊥ < leastGE (fun i ω ↦ ‖X i ω‖) r ω}.indicator (X i))
    (leastGE (fun i ω ↦ ‖X i ω‖) r))
end ProbabilityTheory


