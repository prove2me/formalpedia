-- Prove2me | Definitions.hex_6f.hex_f9.Def_SourceProof_d061a447c2463f779715114f
-- name    : SourceProof_d061a447c2463f779715114f
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T02:57:21.458933+00:00
-- url     : https://prove2.me/theorems/6ff918aa-d133-5ea9-9931-1377439e282e
-- title:
--   Source proof: has Law pre Brownian sub
-- statement:
--   This module preserves the source proof of has Law pre Brownian sub in the Brownian Motion development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/BrownianMotion.lean#L390-L392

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

theorem _root_.Prove2MeSourceProof.h_d061a447c2463f779715114f (s t : ℝ≥0) :
    HasLaw (preBrownian s - preBrownian t) (gaussianReal 0 (nndist s t)) gaussianLimit :=
  _root_.Prove2MeSourceProof.h_ec15ca98ca31b58b2f1479da.hasLaw_sub s t
-- for blueprint

section Measure

end Measure

end ProbabilityTheory


