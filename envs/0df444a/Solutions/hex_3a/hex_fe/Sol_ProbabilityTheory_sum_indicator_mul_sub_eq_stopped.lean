-- Prove2me | solution 1 for ProbabilityTheory.sum_indicator_mul_sub_eq_stopped
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:51:18.451289+00:00
-- url     : https://prove2.me/submissions/ace06794-581a-452b-ab32-703c5b1c5c74

import Definitions.hex_c5.hex_c9.Def_SourceProof_3fe6ecad831dd7754697164e
import Definitions.hex_8d.hex_6a.Def_BrownianMotion_Auxiliary_Filtration_F000_BM8fd8dc52
import Definitions.hex_f1.hex_f7.Def_BrownianMotion_StochasticIntegral_Quasimartingale_Basic_F000_BM8fd8dc52
import Mathlib.Probability.Martingale.Upcrossing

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

section UpcrossingBound

variable {a b : ℝ} {t : ι} {F : Finset ι} {m : ℕ}

end UpcrossingBound

/-! ### Selection of alternating tuples from frequent oscillation -/

section Selection

variable [TopologicalSpace ι] [OrderTopology ι]

variable {T : Set ι} {x d : ι} {a b : ℝ} {ω : Ω}

end Selection

/-! ### Maximal inequality along finite time sets -/



variable {t : ι} {F : Finset ι} {lam : ℝ}

-- todo name


theorem solution (f : ℕ → Ω → ℝ) (lam : ℝ) (n : ℕ) (ω : Ω) :
    ∑ k ∈ range n, {ω' | ∀ j ≤ k, f j ω' ≤ lam}.indicator 1 ω * (f (k + 1) ω - f k ω)
      = f (hittingBtwn f (Set.Ioi lam) 0 n ω) ω - f 0 ω := by
  first
  | exact Prove2MeSourceProof.h_3fe6ecad831dd7754697164e
  | apply Prove2MeSourceProof.h_3fe6ecad831dd7754697164e <;> assumption
