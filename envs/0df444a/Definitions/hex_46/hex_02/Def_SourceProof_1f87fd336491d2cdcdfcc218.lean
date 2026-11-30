-- Prove2me | Definitions.hex_46.hex_02.Def_SourceProof_1f87fd336491d2cdcdfcc218
-- name    : SourceProof_1f87fd336491d2cdcdfcc218
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T05:43:21.635107+00:00
-- url     : https://prove2.me/theorems/4602f235-1da6-442d-815b-c5f4381eecb0
-- title:
--   Source proof: continuous mk
-- statement:
--   This module preserves the source proof of continuous mk in the Brownian motion development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/BrownianMotion.lean#L139-L144

import Definitions.hex_13.hex_83.Def_BrownianMotion_Gaussian_BrownianMotion_F000_BM8fd8dc52
import Definitions.hex_46.hex_e0.Def_SourceProof_33d4b64ac5b316b614d445a3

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
theorem _root_.Prove2MeSourceProof.h_1f87fd336491d2cdcdfcc218 (h : IsPreBrownianReal X P) (ω : Ω) :
    Continuous (h.mk X · ω) := by
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  obtain ⟨U, hu_mem, ⟨C, h⟩⟩ := (_root_.Prove2MeSourceProof.h_33d4b64ac5b316b614d445a3 (h := h)) ω t 4⁻¹ (by norm_num)
    (NNReal.inv_lt_inv (by norm_num) (by norm_num))
  exact (h.continuousOn (by norm_num)).continuousAt hu_mem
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


