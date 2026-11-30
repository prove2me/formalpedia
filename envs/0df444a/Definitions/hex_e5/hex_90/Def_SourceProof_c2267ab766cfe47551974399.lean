-- Prove2me | Definitions.hex_e5.hex_90.Def_SourceProof_c2267ab766cfe47551974399
-- name    : SourceProof_c2267ab766cfe47551974399
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T07:01:45.586962+00:00
-- url     : https://prove2.me/theorems/e5900807-6c40-4de8-8dcd-2b86975ffcd5
-- title:
--   Source proof: has Law restrict brownian
-- statement:
--   This module preserves the source proof of has Law restrict brownian in the Brownian Motion development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/BrownianMotion.lean#L451-L453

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

theorem _root_.Prove2MeSourceProof.h_c2267ab766cfe47551974399 {I : Finset ℝ≥0} :
    HasLaw (fun ω ↦ I.restrict (brownian · ω)) (gaussianProjectiveFamily I) gaussianLimit :=
  _root_.Prove2MeSourceProof.h_7be8f6c16d4e97d51082b39d.hasLaw I
section Measure

end Measure

end ProbabilityTheory


