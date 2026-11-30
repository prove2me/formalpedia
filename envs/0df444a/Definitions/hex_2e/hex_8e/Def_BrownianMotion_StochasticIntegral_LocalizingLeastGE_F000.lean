-- Prove2me | Definitions.hex_2e.hex_8e.Def_BrownianMotion_StochasticIntegral_LocalizingLeastGE_F000
-- name    : BrownianMotion_StochasticIntegral_LocalizingLeastGE_F000
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T02:01:23.513244+00:00
-- url     : https://prove2.me/theorems/2e8ee813-a6e5-4bac-8e15-dec3ecd30e4d
-- title:
--   BrownianMotion definitions: Localizing Least GE
-- statement:
--   This module preserves the definitions and supporting declarations in the Localizing Least GE development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/LocalizingLeastGE.lean#L22-L22

import Definitions.hex_57.hex_a9.Def_BrownianMotion_Auxiliary_Adapted_F002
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

instance {ι : Type*} [LE ι] [OrderTop ι] [OrderBot ι] : BoundedOrder ι where
end ProbabilityTheory


