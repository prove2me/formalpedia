-- Prove2me | Definitions.hex_bb.hex_ec.Def_SourceProof_02d3eda6330f64de13fba2e1
-- name    : SourceProof_02d3eda6330f64de13fba2e1
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T05:14:03.634828+00:00
-- url     : https://prove2.me/theorems/bbecc5de-01cc-5f52-bb34-d6acc3775f84
-- title:
--   Source proof: measurable mk
-- statement:
--   This module preserves the source proof of measurable mk in the Brownian Motion development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/BrownianMotion.lean#L130-L133

import Definitions.hex_13.hex_83.Def_BrownianMotion_Gaussian_BrownianMotion_F000_BM8fd8dc52
import Definitions.hex_10.hex_21.Def_SourceProof_897f4468bda055e30d77d502

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Brownian motion

-/

@[expose] public section

open MeasureTheory NNReal WithLp Finset MeasurableSpace Filtration Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction

variable {T Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

namespace ProbabilityTheory

section IsPreBrownianReal

variable (X : ℝ≥0 → Ω → ℝ)

variable {X} {P : Measure Ω}

namespace IsPreBrownianReal
@[fun_prop]
theorem _root_.Prove2MeSourceProof.h_02d3eda6330f64de13fba2e1 (h : IsPreBrownianReal X P) (t : ℝ≥0) :
    Measurable (h.mk X t) :=
  (_root_.Prove2MeSourceProof.h_897f4468bda055e30d77d502 (h := h)).choose_spec.1 t
end IsPreBrownianReal

end IsPreBrownianReal

section IsBrownianReal

variable (X : ℝ≥0 → Ω → ℝ)

variable {X}

end IsBrownianReal

-- for blueprint

-- for blueprint

section Measure

end Measure

end ProbabilityTheory


