-- Prove2me | Definitions.hex_9e.hex_3a.Def_BrownianMotion_Gaussian_BrownianMotion_F003
-- name    : BrownianMotion_Gaussian_BrownianMotion_F003
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T05:15:28.532992+00:00
-- url     : https://prove2.me/theorems/9e3ae4ba-c8ed-4bfb-91c9-8179cf01ac3d
-- title:
--   BrownianMotion definitions: Brownian Motion
-- statement:
--   This module preserves the definitions and supporting declarations in the Brownian Motion development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/BrownianMotion.lean#L425-L426

import Definitions.hex_13.hex_83.Def_BrownianMotion_Gaussian_BrownianMotion_F000_BM8fd8dc52
import Definitions.hex_45.hex_7a.Def_BrownianMotion_Gaussian_BrownianMotion_F002_BM8fd8dc52
import Definitions.hex_18.hex_2e.Def_BrownianMotion_Gaussian_ProjectiveLimit_F003
import Definitions.hex_ce.hex_c4.Def_SourceProof_ec15ca98ca31b58b2f1479da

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

end IsBrownianReal

-- for blueprint

noncomputable
def brownian : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ := _root_.Prove2MeSourceProof.h_ec15ca98ca31b58b2f1479da.mk
-- for blueprint

section Measure

end Measure

end ProbabilityTheory


