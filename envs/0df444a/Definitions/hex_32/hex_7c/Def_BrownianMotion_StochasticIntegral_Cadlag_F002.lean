-- Prove2me | Definitions.hex_32.hex_7c.Def_BrownianMotion_StochasticIntegral_Cadlag_F002
-- name    : BrownianMotion_StochasticIntegral_Cadlag_F002
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T00:25:43.75984+00:00
-- url     : https://prove2.me/theorems/327c3db3-2b2f-523c-a4b7-e93250af11c2
-- title:
--   BrownianMotion definitions: Cadlag
-- statement:
--   This module preserves the definitions and supporting declarations in the Cadlag development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Cadlag.lean#L123-L127

import Definitions.hex_17.hex_66.Def_BrownianMotion_P2MCompat_Mathlib_Topology_Order_Cadlag_F001
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.Compact

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-! # cadlag functions

-/

@[expose] public section

open Filter TopologicalSpace Bornology
open scoped Topology ENNReal

variable {ι E : Type*} [TopologicalSpace ι]

section Jump

end Jump

@[to_additive (attr := to_fun)]
lemma IsCadlag.inv {E : Type*} [Inv E] [TopologicalSpace E] [ContinuousInv E] [Preorder ι]
    {f : ι → E} (hf : IsCadlag f) :
    IsCadlag (f⁻¹) :=
  hf.continuous_comp continuous_inv


