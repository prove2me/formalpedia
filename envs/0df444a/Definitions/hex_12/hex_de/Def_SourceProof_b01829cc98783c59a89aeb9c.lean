-- Prove2me | Definitions.hex_12.hex_de.Def_SourceProof_b01829cc98783c59a89aeb9c
-- name    : SourceProof_b01829cc98783c59a89aeb9c
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:00:55.747289+00:00
-- url     : https://prove2.me/theorems/12de2ce9-35d1-55ec-8dfc-8dce5baeb494
-- title:
--   Source proof: strongly Adapted
-- statement:
--   This module preserves the source proof of strongly Adapted in the Basic development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Quasimartingale/Basic.lean#L49-L50

import Definitions.hex_f1.hex_f7.Def_BrownianMotion_StochasticIntegral_Quasimartingale_Basic_F000_BM8fd8dc52

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-! # Real quasimartingales -/

@[expose] public section

open MeasureTheory
open scoped Function ProbabilityTheory.SimpleProcess

namespace ProbabilityTheory

variable {ι Ω : Type*} [LinearOrder ι] [OrderBot ι]
  {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ} {μ : Measure Ω}
  {X : ι → Ω → ℝ}

/-! ### Almost-sure regularity along countable time sets -/

-- todo: to be superceded by a more general `IsQuasimartingale`

namespace IsRealQuasimartingale
theorem _root_.Prove2MeSourceProof.h_b01829cc98783c59a89aeb9c (hX : IsRealQuasimartingale 𝓕 X μ) :
    StronglyAdapted 𝓕 X := hX.adapted.stronglyAdapted
end IsRealQuasimartingale

/-! ### Martingales and submartingales are quasimartingales -/

end ProbabilityTheory


