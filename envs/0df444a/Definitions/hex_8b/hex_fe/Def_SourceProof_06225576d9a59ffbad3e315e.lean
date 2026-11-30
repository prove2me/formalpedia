-- Prove2me | Definitions.hex_8b.hex_fe.Def_SourceProof_06225576d9a59ffbad3e315e
-- name    : SourceProof_06225576d9a59ffbad3e315e
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:20:35.347206+00:00
-- url     : https://prove2.me/theorems/8bfe5bfd-cc5b-4ae2-ab79-24ca5d7d2dec
-- title:
--   Source proof: fin Idx lt of lt
-- statement:
--   This module preserves the source proof of fin Idx lt of lt in the Maximal Inequality development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Quasimartingale/MaximalInequality.lean#L41-L43

import Definitions.hex_da.hex_1b.Def_BrownianMotion_StochasticIntegral_Quasimartingale_MaximalInequality_F000_BM8fd8dc52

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

theorem _root_.Prove2MeSourceProof.h_06225576d9a59ffbad3e315e (hkl : k < l) (hl : l < #F) : finIdx F t k < finIdx F t l := by
  rw [ProbabilityTheory.finIdx, ProbabilityTheory.finIdx, dif_pos (hkl.trans hl), dif_pos hl]
  exact mod_cast (F.orderIsoOfFin rfl).strictMono (mod_cast hkl)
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

end Maximal

/-! ## Maximal inequality for countable sets -/

section CountableEvents

variable {T : Set ι} {t : ι} {a b lam : ℝ} {m : ℕ}

variable [OrderBot ι]

end CountableEvents

end ProbabilityTheory


