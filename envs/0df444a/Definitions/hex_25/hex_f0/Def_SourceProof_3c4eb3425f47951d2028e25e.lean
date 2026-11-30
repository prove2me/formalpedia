-- Prove2me | Definitions.hex_25.hex_f0.Def_SourceProof_3c4eb3425f47951d2028e25e
-- name    : SourceProof_3c4eb3425f47951d2028e25e
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T05:14:42.321189+00:00
-- url     : https://prove2.me/theorems/25f05dcc-ae15-4a05-ad2c-d3041152c638
-- title:
--   Source proof: mk ae eq
-- statement:
--   This module preserves the source proof of mk ae eq in the Brownian motion development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/BrownianMotion.lean#L135-L137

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
theorem _root_.Prove2MeSourceProof.h_3c4eb3425f47951d2028e25e (h : IsPreBrownianReal X P) (t : ℝ≥0) :
    h.mk X t =ᵐ[P] X t :=
  (_root_.Prove2MeSourceProof.h_897f4468bda055e30d77d502 (h := h)).choose_spec.2.1 t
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


