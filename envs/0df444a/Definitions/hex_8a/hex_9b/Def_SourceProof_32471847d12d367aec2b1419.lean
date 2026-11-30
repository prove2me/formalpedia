-- Prove2me | Definitions.hex_8a.hex_9b.Def_SourceProof_32471847d12d367aec2b1419
-- name    : SourceProof_32471847d12d367aec2b1419
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:36:10.884291+00:00
-- url     : https://prove2.me/theorems/8a9b9a18-f438-438a-8583-0446d8f87a2a
-- title:
--   Source proof: fin Idx zero eq bot
-- statement:
--   This module preserves the source proof of fin Idx zero eq bot in the Maximal Inequality development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Quasimartingale/MaximalInequality.lean#L63-L68

import Definitions.hex_8b.hex_fe.Def_SourceProof_06225576d9a59ffbad3e315e
import Definitions.hex_32.hex_32.Def_SourceProof_7e584483f2ade88065bea242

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

theorem _root_.Prove2MeSourceProof.h_32471847d12d367aec2b1419 [OrderBot ι] (hbot : ⊥ ∈ F) : finIdx F t 0 = ⊥ := by
  have hcard : 0 < #F := card_pos.2 ⟨⊥, hbot⟩
  obtain ⟨k, hk, hkeq⟩ := _root_.Prove2MeSourceProof.h_7e584483f2ade88065bea242 (t := t) hbot
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · exact hkeq
  · exact le_bot_iff.1 (hkeq ▸ (_root_.Prove2MeSourceProof.h_06225576d9a59ffbad3e315e hkpos hk).le)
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


