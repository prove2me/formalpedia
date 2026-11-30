-- Prove2me | solution 1 for ProbabilityTheory.IsPreBrownianReal.measurable_mk
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-28T15:48:17.126219+00:00
-- url     : https://prove2.me/submissions/32307d7c-5820-4c18-9f55-4a83fd9224ed

import Definitions.hex_bb.hex_ec.Def_SourceProof_02d3eda6330f64de13fba2e1

import Definitions.hex_13.hex_83.Def_BrownianMotion_Gaussian_BrownianMotion_F000_BM8fd8dc52

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Brownian motion

-/


open MeasureTheory NNReal WithLp Finset MeasurableSpace Filtration Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction

variable {T Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

open ProbabilityTheory


variable (X : ℝ≥0 → Ω → ℝ)

variable {X} {P : Measure Ω}

@[fun_prop]
theorem solution (h : IsPreBrownianReal X P) (t : ℝ≥0) :
    Measurable (h.mk X t) := by
  first
  | exact Prove2MeSourceProof.h_02d3eda6330f64de13fba2e1
  | apply Prove2MeSourceProof.h_02d3eda6330f64de13fba2e1 <;> assumption

