-- Prove2me | Definitions.hex_cb.hex_7d.Def_SourceProof_fdb2730372588e1829c5d0cd
-- name    : SourceProof_fdb2730372588e1829c5d0cd
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:56:08.688147+00:00
-- url     : https://prove2.me/theorems/cb7dda8e-1abb-5022-8037-919503d8b55b
-- title:
--   Source proof: alt Set eq upcrossings Before
-- statement:
--   This module preserves the source proof of alt Set eq upcrossings Before in the Maximal Inequality development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Quasimartingale/MaximalInequality.lean#L235-L262

import Definitions.hex_da.hex_1b.Def_BrownianMotion_StochasticIntegral_Quasimartingale_MaximalInequality_F000_BM8fd8dc52
import Definitions.hex_26.hex_06.Def_BrownianMotion_StochasticIntegral_Quasimartingale_MaximalInequality_F003_BM8fd8dc52
import Definitions.hex_8b.hex_fe.Def_SourceProof_06225576d9a59ffbad3e315e
import Definitions.hex_ad.hex_c2.Def_SourceProof_17683012ceda8988fdc379c5
import Definitions.hex_25.hex_ce.Def_SourceProof_42d199daffea487936d64d49
import Definitions.hex_32.hex_32.Def_SourceProof_7e584483f2ade88065bea242
import Definitions.hex_8a.hex_20.Def_SourceProof_d5d96a66ec33cee4f5fb2514
import Definitions.hex_78.hex_c1.Def_SourceProof_fe999cb8170900d5fe5aa7da_BM8fd8dc52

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


theorem _root_.Prove2MeSourceProof.h_fdb2730372588e1829c5d0cd (hab : a < b) :
    altSet X F a b m = {ω | m ≤ upcrossingsBefore a b (fun k ↦ X (finIdx F t k)) #F ω} := by
  refine subset_antisymm ?_ ?_
  · rintro ω ⟨c, hc1, hc2, hca, hcb⟩
    have hex : ∀ i, i < 2 * m → ∃ k, k < #F ∧ ProbabilityTheory.finIdx F t k = c i :=
      fun i hi ↦ _root_.Prove2MeSourceProof.h_7e584483f2ade88065bea242 (hc2 i hi)
    let c' : ℕ → ℕ := fun i ↦ if hi : i < 2 * m then (hex i hi).choose else 0
    have hc'spec : ∀ i (hi : i < 2 * m), c' i < #F ∧ ProbabilityTheory.finIdx F t (c' i) = c i := by grind
    refine _root_.Prove2MeSourceProof.h_fe999cb8170900d5fe5aa7da hab (c := c') ?_ (by grind) ?_ ?_
    · intro i hi
      obtain ⟨hlt1, heq1⟩ := hc'spec i (by lia)
      obtain ⟨hlt2, heq2⟩ := hc'spec (i + 1) hi
      rw [← _root_.Prove2MeSourceProof.h_d5d96a66ec33cee4f5fb2514 (t := t) hlt1 hlt2, heq1, heq2]
      exact hc1 i hi
    · intro i hi
      obtain ⟨_, heq⟩ := hc'spec (2 * i) (by lia)
      simp only [heq]
      exact hca i hi
    · intro i hi
      obtain ⟨_, heq⟩ := hc'spec (2 * i + 1) (by lia)
      simp only [heq]
      exact hcb i hi
  · intro ω hω
    obtain ⟨c, hmono, hcN, ha, hb⟩ := _root_.Prove2MeSourceProof.h_17683012ceda8988fdc379c5 hab hω
    exact ⟨fun i ↦ ProbabilityTheory.finIdx F t (c i), fun i hi ↦ _root_.Prove2MeSourceProof.h_06225576d9a59ffbad3e315e (hmono i hi) (hcN (i + 1) hi),
      fun i hi ↦ _root_.Prove2MeSourceProof.h_42d199daffea487936d64d49 (hcN i hi), fun i hi ↦ ha i hi, fun i hi ↦ hb i hi⟩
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


