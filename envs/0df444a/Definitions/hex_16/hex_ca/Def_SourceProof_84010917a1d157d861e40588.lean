-- Prove2me | Definitions.hex_16.hex_ca.Def_SourceProof_84010917a1d157d861e40588
-- name    : SourceProof_84010917a1d157d861e40588
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T07:01:19.007931+00:00
-- url     : https://prove2.me/theorems/16caa400-c3d7-4775-93df-4e35c164d8f9
-- title:
--   Source proof: has Law brownian
-- statement:
--   This module preserves the source proof of has Law brownian in the Brownian Motion development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/BrownianMotion.lean#L455-L457

import Definitions.hex_9e.hex_3a.Def_BrownianMotion_Gaussian_BrownianMotion_F003
import Definitions.hex_df.hex_e9.Def_SourceProof_0a90446ad3ab5aba302d513d
import Definitions.hex_e6.hex_67.Def_SourceProof_7be8f6c16d4e97d51082b39d
import Definitions.hex_8c.hex_88.Def_SourceProof_e95e8e626a4f88c77ca80590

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

theorem _root_.Prove2MeSourceProof.h_84010917a1d157d861e40588 : HasLaw (fun ω ↦ (brownian · ω)) gaussianLimit gaussianLimit :=
  (_root_.Prove2MeSourceProof.h_0a90446ad3ab5aba302d513d (hX := ((_root_.Prove2MeSourceProof.h_7be8f6c16d4e97d51082b39d).toIsPreBrownianReal)))
    (measurable_pi_iff.mpr fun t ↦ _root_.Prove2MeSourceProof.h_e95e8e626a4f88c77ca80590 t).aemeasurable
section Measure

end Measure

end ProbabilityTheory


