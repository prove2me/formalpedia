-- Prove2me | Definitions.hex_62.hex_54.Def_SourceProof_61f65f04a2b49a80876eeb1e
-- name    : SourceProof_61f65f04a2b49a80876eeb1e
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T06:09:40.298439+00:00
-- url     : https://prove2.me/theorems/62542399-42cd-426e-83b9-0f6d6b7e99db
-- title:
--   Source proof: is Brownian Real mk
-- statement:
--   This module preserves the source proof of is Brownian Real mk in the Brownian motion development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/BrownianMotion.lean#L197-L200

import Definitions.hex_46.hex_02.Def_SourceProof_1f87fd336491d2cdcdfcc218
import Definitions.hex_25.hex_f0.Def_SourceProof_3c4eb3425f47951d2028e25e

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

end IsPreBrownianReal

section IsBrownianReal

variable (X : ℝ≥0 → Ω → ℝ)

variable {X}

namespace IsPreBrownianReal
theorem _root_.Prove2MeSourceProof.h_61f65f04a2b49a80876eeb1e (h : IsPreBrownianReal X P) :
    IsBrownianReal (h.mk X) P where
  toIsPreBrownianReal := h.congr fun _ ↦ ((_root_.Prove2MeSourceProof.h_3c4eb3425f47951d2028e25e (h := h)) _).symm
  cont := ae_of_all _ (_root_.Prove2MeSourceProof.h_1f87fd336491d2cdcdfcc218 (h := h))
end IsPreBrownianReal

end IsBrownianReal

-- for blueprint

-- for blueprint

section Measure

end Measure

end ProbabilityTheory


