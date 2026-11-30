-- Prove2me | solution 2 for ProbabilityTheory.mul_upcrossingsBefore_le_integral_add_posPart
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-28T15:46:33.905337+00:00
-- url     : https://prove2.me/submissions/a99f94cc-baea-4c3e-a648-260ec4ea830d

import Definitions.hex_9e.hex_e5.Def_SourceProof_15c4253e585d18fad3860878

import Definitions.hex_f9.hex_df.Def_BrownianMotion_StochasticIntegral_Quasimartingale_MaximalInequality_F002_BM8fd8dc52
import Definitions.hex_37.hex_50.Def_SourceProof_a5192821cf55d6ffddf3ace8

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

section Bridge

variable {F : Finset ι} {t : ι} {k l : ℕ}

end Bridge

/-! ### Upcrossing and alternation bounds along finite time sets -/



variable {a b : ℝ} {t : ι} {F : Finset ι} {m : ℕ}

theorem solution [OrderBot ι]
    (hX : StronglyAdapted 𝓕 X) (hab : a < b) (hF : ∀ s ∈ F, s ≤ t) (ω : Ω) :
    letI f : ℕ → Ω → ℝ := fun k ω ↦ X (finIdx F t k) ω
    haveI hadapt : StronglyAdapted (𝓕.indexComap (_root_.Prove2MeSourceProof.h_a5192821cf55d6ffddf3ace8 hF)) f :=
      fun j ↦ hX (finIdx F t j)
    letI S := elemPredSetOfSeq (W := upcrossingStrat a b f #F) (_root_.Prove2MeSourceProof.h_a5192821cf55d6ffddf3ace8 hF) #F fun k _ ↦
      (hadapt.upcrossingStrat k).measurable
    (b - a) * (upcrossingsBefore a b f #F ω : ℝ)
      ≤ (S.indicator (1 : ℝ) ● X) t ω + (a - X t ω)⁺ := by
  first
  | exact Prove2MeSourceProof.h_15c4253e585d18fad3860878
  | apply Prove2MeSourceProof.h_15c4253e585d18fad3860878 <;> assumption

