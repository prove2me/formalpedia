-- Prove2me | Definitions.hex_c3.hex_aa.Def_SourceProof_99f5f3b5e269b687b728863f
-- name    : SourceProof_99f5f3b5e269b687b728863f
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T02:42:24.896431+00:00
-- url     : https://prove2.me/theorems/c3aab520-ad62-4a59-b0f1-73e1b43a539a
-- title:
--   Source proof: has Law pre Brownian
-- statement:
--   This module preserves the source proof of has Law pre Brownian in the Brownian Motion development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/BrownianMotion.lean#L371-L373

import Definitions.hex_45.hex_7a.Def_BrownianMotion_Gaussian_BrownianMotion_F002_BM8fd8dc52
import Definitions.hex_18.hex_2e.Def_BrownianMotion_Gaussian_ProjectiveLimit_F003
import Definitions.hex_c1.hex_d7.Def_SourceProof_6ac8da356f75f8c0341fb491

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

theorem _root_.Prove2MeSourceProof.h_99f5f3b5e269b687b728863f : HasLaw (fun ω ↦ (preBrownian · ω)) gaussianLimit gaussianLimit where
  aemeasurable := (measurable_pi_iff.mpr _root_.Prove2MeSourceProof.h_6ac8da356f75f8c0341fb491).aemeasurable
  map_eq := Measure.map_id
-- for blueprint

-- for blueprint

section Measure

end Measure

end ProbabilityTheory


