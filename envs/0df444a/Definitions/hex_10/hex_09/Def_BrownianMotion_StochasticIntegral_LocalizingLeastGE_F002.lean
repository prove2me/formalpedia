-- Prove2me | Definitions.hex_10.hex_09.Def_BrownianMotion_StochasticIntegral_LocalizingLeastGE_F002
-- name    : BrownianMotion_StochasticIntegral_LocalizingLeastGE_F002
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:09:43.372066+00:00
-- url     : https://prove2.me/theorems/1009b983-d3e0-480f-8b20-4b8257736ca7
-- title:
--   BrownianMotion definitions: Localizing Least GE
-- statement:
--   This module preserves the definitions and supporting declarations in the Localizing Least GE development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/LocalizingLeastGE.lean#L95-L105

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

@[to_dual]
lemma _root_.WithBot.unbotA_inj {α : Type*} [Nonempty α] {a b : WithBot α}
    (ha : a ≠ ⊥) (hb : b ≠ ⊥) :
    a.unbotA = b.unbotA ↔ a = b := by
  rw [WithBot.unbotA_eq_unbot ha, WithBot.unbotA_eq_unbot hb]
  exact WithBot.unbot_inj ha hb
@[to_dual (attr := simp)]
lemma _root_.WithBot.coe_unbotA {α : Type*} [Nonempty α] {x : WithBot α} (hx : x ≠ ⊥) :
    x.unbotA = x := by
  rw [WithBot.unbotA_eq_unbot hx, WithBot.coe_unbot]
end ProbabilityTheory


