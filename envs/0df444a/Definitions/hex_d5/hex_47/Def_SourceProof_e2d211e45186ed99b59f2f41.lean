-- Prove2me | Definitions.hex_d5.hex_47.Def_SourceProof_e2d211e45186ed99b59f2f41
-- name    : SourceProof_e2d211e45186ed99b59f2f41
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T05:41:02.182642+00:00
-- url     : https://prove2.me/theorems/d547c9a8-e705-4c8a-8ae5-ef3fcfcfb188
-- title:
--   Source proof: mem Holder brownian
-- statement:
--   This module preserves the source proof of mem Holder brownian in the Brownian Motion development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/BrownianMotion.lean#L436-L438

import Definitions.hex_9e.hex_3a.Def_BrownianMotion_Gaussian_BrownianMotion_F003
import Definitions.hex_46.hex_e0.Def_SourceProof_33d4b64ac5b316b614d445a3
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

theorem _root_.Prove2MeSourceProof.h_e2d211e45186ed99b59f2f41 (ω : ℝ≥0 → ℝ) (t : ℝ≥0) (β : ℝ≥0) (hβ_pos : 0 < β) (hβ_lt : β < 2⁻¹) :
    ∃ U ∈ 𝓝 t, ∃ C, HolderOnWith C β (brownian · ω) U :=
  (_root_.Prove2MeSourceProof.h_33d4b64ac5b316b614d445a3 (h := _root_.Prove2MeSourceProof.h_ec15ca98ca31b58b2f1479da)) ω t β hβ_pos hβ_lt
-- for blueprint

section Measure

end Measure

end ProbabilityTheory


