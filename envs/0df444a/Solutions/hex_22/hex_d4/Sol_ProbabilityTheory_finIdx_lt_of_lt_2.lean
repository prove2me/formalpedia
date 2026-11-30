-- Prove2me | solution 2 for ProbabilityTheory.finIdx_lt_of_lt
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-28T15:46:57.469568+00:00
-- url     : https://prove2.me/submissions/a863e71c-0cb5-4a8c-a9c6-2a0f10b19e36

import Definitions.hex_8b.hex_fe.Def_SourceProof_06225576d9a59ffbad3e315e

import Definitions.hex_da.hex_1b.Def_BrownianMotion_StochasticIntegral_Quasimartingale_MaximalInequality_F000_BM8fd8dc52

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rohit Manokaran, Rémy Degenne
-/

/-! # Maximal inequality for real quasimartingales -/


open MeasureTheory Finset Filter
open scoped ENNReal Topology MeasureTheory ProbabilityTheory.SimpleProcess

open ProbabilityTheory

variable {ι Ω : Type*} [LinearOrder ι]
  {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ} {μ : Measure Ω}
  {X : ι → Ω → ℝ} {τ σ : Ω → WithTop ι} {i : ι}



variable {F : Finset ι} {t : ι} {k l : ℕ}

theorem solution (hkl : k < l) (hl : l < #F) : finIdx F t k < finIdx F t l := by
  first
  | exact Prove2MeSourceProof.h_06225576d9a59ffbad3e315e
  | apply Prove2MeSourceProof.h_06225576d9a59ffbad3e315e <;> assumption

