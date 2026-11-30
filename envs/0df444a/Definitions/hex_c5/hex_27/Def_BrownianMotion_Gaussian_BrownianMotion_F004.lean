-- Prove2me | Definitions.hex_c5.hex_27.Def_BrownianMotion_Gaussian_BrownianMotion_F004
-- name    : BrownianMotion_Gaussian_BrownianMotion_F004
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T06:35:42.198054+00:00
-- url     : https://prove2.me/theorems/c52771ef-f064-4d17-b11e-6005d043485d
-- title:
--   BrownianMotion definitions: Brownian Motion
-- statement:
--   This module preserves the definitions and supporting declarations in the Brownian Motion development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/BrownianMotion.lean#L487-L493

import Definitions.hex_9e.hex_3a.Def_BrownianMotion_Gaussian_BrownianMotion_F003
import Definitions.hex_aa.hex_b7.Def_BrownianMotion_P2MCompat_Mathlib_MeasureTheory_Constructions_BorelSpace_ContinuousMap_F001
import Definitions.hex_4d.hex_a4.Def_SourceProof_0129182f737e7ec760682fd7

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

section Measure

noncomputable
def wienerMeasureAux : Measure {f : ℝ≥0 → ℝ // Continuous f} :=
  gaussianLimit.map (fun ω ↦ (⟨fun t ↦ brownian t ω, _root_.Prove2MeSourceProof.h_0129182f737e7ec760682fd7 ω⟩))
noncomputable
def wienerMeasure : Measure C(ℝ≥0, ℝ) :=
  wienerMeasureAux.map (MeasurableEquiv.continuousMapToFun ℝ≥0 ℝ).symm
end Measure

end ProbabilityTheory


