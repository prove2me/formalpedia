-- Prove2me | Definitions.hex_ff.hex_31.Def_SourceProof_202115d17665eb096f418438
-- name    : SourceProof_202115d17665eb096f418438
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T07:01:48.75604+00:00
-- url     : https://prove2.me/theorems/ff314640-c635-4132-b8d1-2e4c7b696cdf
-- title:
--   Source proof: has Law brownian sub
-- statement:
--   This module preserves the source proof of has Law brownian sub in the Brownian Motion development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/BrownianMotion.lean#L463-L465

import Definitions.hex_9e.hex_3a.Def_BrownianMotion_Gaussian_BrownianMotion_F003
import Definitions.hex_e6.hex_67.Def_SourceProof_7be8f6c16d4e97d51082b39d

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

-- for blueprint

theorem _root_.Prove2MeSourceProof.h_202115d17665eb096f418438 {s t : ℝ≥0} :
    HasLaw (brownian s - brownian t) (gaussianReal 0 (nndist s t)) gaussianLimit :=
  _root_.Prove2MeSourceProof.h_7be8f6c16d4e97d51082b39d.hasLaw_sub s t
section Measure

end Measure

end ProbabilityTheory


