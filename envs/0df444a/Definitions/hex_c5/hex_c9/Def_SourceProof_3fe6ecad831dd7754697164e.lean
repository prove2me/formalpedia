-- Prove2me | Definitions.hex_c5.hex_c9.Def_SourceProof_3fe6ecad831dd7754697164e
-- name    : SourceProof_3fe6ecad831dd7754697164e
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:21:12.414785+00:00
-- url     : https://prove2.me/theorems/c5c989b9-2738-4e96-bb42-c87d668c6523
-- title:
--   Source proof: sum indicator mul sub eq stopped
-- statement:
--   This module preserves the source proof of sum indicator mul sub eq stopped in the Maximal Inequality development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Quasimartingale/MaximalInequality.lean#L467-L473

import Definitions.hex_8d.hex_6a.Def_BrownianMotion_Auxiliary_Filtration_F000_BM8fd8dc52
import Definitions.hex_f1.hex_f7.Def_BrownianMotion_StochasticIntegral_Quasimartingale_Basic_F000_BM8fd8dc52
import Definitions.hex_27.hex_17.Def_SourceProof_870fd1449c6f7baaa401eb2d
import Mathlib.Probability.Martingale.Upcrossing

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rohit Manokaran, Rémy Degenne
-/

/-! # Maximal inequality for real quasimartingales -/

@[expose] public section

open MeasureTheory Finset Filter
open scoped ENNReal Topology MeasureTheory ProbabilityTheory.SimpleProcess

namespace ProbabilityTheory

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

section Maximal

variable {t : ι} {F : Finset ι} {lam : ℝ}

-- todo name


theorem _root_.Prove2MeSourceProof.h_3fe6ecad831dd7754697164e (f : ℕ → Ω → ℝ) (lam : ℝ) (n : ℕ) (ω : Ω) :
    ∑ k ∈ range n, {ω' | ∀ j ≤ k, f j ω' ≤ lam}.indicator 1 ω * (f (k + 1) ω - f k ω)
      = f (hittingBtwn f (Set.Ioi lam) 0 n ω) ω - f 0 ω := by
  convert _root_.Prove2MeSourceProof.h_870fd1449c6f7baaa401eb2d f (Set.Ioi lam) n ω
  simp
end Maximal

/-! ## Maximal inequality for countable sets -/

section CountableEvents

variable {T : Set ι} {t : ι} {a b lam : ℝ} {m : ℕ}

variable [OrderBot ι]

end CountableEvents

end ProbabilityTheory


