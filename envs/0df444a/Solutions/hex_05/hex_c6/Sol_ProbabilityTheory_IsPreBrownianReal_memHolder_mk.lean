-- Prove2me | solution 1 for ProbabilityTheory.IsPreBrownianReal.memHolder_mk
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:26:25.440056+00:00
-- url     : https://prove2.me/submissions/25f90b65-5891-4ff1-9225-121fb458759f

import Definitions.hex_46.hex_e0.Def_SourceProof_33d4b64ac5b316b614d445a3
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

theorem solution (h : IsPreBrownianReal X P) (ω : Ω) (t : ℝ≥0) (β : ℝ≥0)
    (hβ_pos : 0 < β) (hβ_lt : β < 2⁻¹) :
    ∃ U ∈ 𝓝 t, ∃ C, HolderOnWith C β (h.mk X · ω) U := by
  first
  | exact Prove2MeSourceProof.h_33d4b64ac5b316b614d445a3
  | apply Prove2MeSourceProof.h_33d4b64ac5b316b614d445a3 <;> assumption
