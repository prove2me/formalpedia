-- Prove2me | Definitions.hex_c4.hex_cf.Def_BrownianMotion_StochasticIntegral_Cadlag_F001_BM8fd8dc52
-- name    : BrownianMotion_StochasticIntegral_Cadlag_F001_BM8fd8dc52
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T00:25:52.416363+00:00
-- url     : https://prove2.me/theorems/c4cfe81f-1d61-4cc8-840e-918f1b9539d7
-- title:
--   BrownianMotion definitions: Cadlag
-- statement:
--   This module preserves the definitions and supporting declarations in the Cadlag development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Cadlag.lean#L50-L53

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

/-- The set of large left jump times. -/
def largeLeftJumpSet [TopologicalSpace E] [LinearOrder ι] (f : ι → E)
    (v : Set (E × E)) : Set ι :=
  {t | ⟨f t, f.leftLim t⟩ ∉ v}
end Jump


