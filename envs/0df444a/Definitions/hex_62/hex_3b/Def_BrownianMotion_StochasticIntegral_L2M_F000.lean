-- Prove2me | Definitions.hex_62.hex_3b.Def_BrownianMotion_StochasticIntegral_L2M_F000
-- name    : BrownianMotion_StochasticIntegral_L2M_F000
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:57:27.866075+00:00
-- url     : https://prove2.me/theorems/623b7380-abea-5d76-b792-a767272009e8
-- title:
--   BrownianMotion definitions: L2 M
-- statement:
--   This module preserves the definitions and supporting declarations in the L2 M development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/L2M.lean#L30-L32

import Definitions.hex_a6.hex_8e.Def_BrownianMotion_StochasticIntegral_Predictable_F001
import Definitions.hex_59.hex_13.Def_BrownianMotion_StochasticIntegral_Predictable_F003
import Definitions.hex_31.hex_fb.Def_BrownianMotion_StochasticIntegral_Predictable_F004
import Definitions.hex_2f.hex_42.Def_SourceProof_7fbb8488ca244ebebcc8fd16

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-! # L2M space

-/

@[expose] public section

open MeasureTheory Filter Function TopologicalSpace
open scoped ENNReal

namespace ProbabilityTheory

variable {T Ω E : Type*} [LinearOrder T] [TopologicalSpace T] [OrderBot T]
  [OrderTopology T] [MeasurableSpace T] [BorelSpace T]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {X Y : T → Ω → E} {𝓕 : Filtration T mΩ}

-- this will be specialized in a later definition to the measure
-- coming from the quadratic variation of a martingale
/-- L2 space of predictable processes with respect to a product measure. -/
noncomputable
def L2Predictable (μ : Measure T) (P : Measure Ω) := Lp E 2 ((μ.prod P).trim (_root_.Prove2MeSourceProof.h_7fbb8488ca244ebebcc8fd16 (𝓕 := 𝓕)))
end ProbabilityTheory


