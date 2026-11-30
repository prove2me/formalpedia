-- Prove2me | Definitions.hex_3e.hex_cd.Def_SourceProof_733974805f12ae32326acb03
-- name    : SourceProof_733974805f12ae32326acb03
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T02:09:41.170873+00:00
-- url     : https://prove2.me/theorems/3ecd165e-8475-4372-af8f-0d413df25ffc
-- title:
--   Source proof: measure bi Union alt Set le
-- statement:
--   This module preserves the source proof of measure bi Union alt Set le in the Maximal Inequality development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Quasimartingale/MaximalInequality.lean#L730-L750

import Definitions.hex_28.hex_6e.Def_SourceProof_2feff8ee96645f9a0d6c2624
import Definitions.hex_e2.hex_84.Def_SourceProof_8ffa10c18e9404a9cebc3995
import Definitions.hex_e8.hex_95.Def_SourceProof_b29460a944401e18d95b0f28
import Definitions.hex_72.hex_a4.Def_SourceProof_c125001dbc0d358fce5b6d14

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

end Maximal

/-! ## Maximal inequality for countable sets -/

section CountableEvents

variable {T : Set ι} {t : ι} {a b lam : ℝ} {m : ℕ}

variable [OrderBot ι]


theorem _root_.Prove2MeSourceProof.h_733974805f12ae32326acb03 [IsFiniteMeasure μ]
    (hX : IsRealQuasimartingale 𝓕 X μ)
    (hab : a < b) (hm : 0 < m) (hT : T.Countable) (t : ι) :
    μ (⋃ F ∈ {F : Finset ι | ↑F ⊆ T ∩ Set.Iic t}, altSet X F a b m)
      ≤ ENNReal.ofReal ((variationBound X 𝓕 μ t + ∫ ω, (a - X t ω)⁺ ∂μ) / (b - a) / m) := by
  have hcnt : {F : Finset ι | ↑F ⊆ T ∩ Set.Iic t}.Countable :=
    _root_.Prove2MeSourceProof.h_8ffa10c18e9404a9cebc3995 (hT.mono Set.inter_subset_left)
  have hdir : DirectedOn (Function.onFun (· ⊆ ·) fun F : Finset ι ↦ ProbabilityTheory.altSet X F a b m)
      {F : Finset ι | ↑F ⊆ T ∩ Set.Iic t} :=
    fun F₁ h₁ F₂ h₂ ↦ ⟨F₁ ∪ F₂, by grind, _root_.Prove2MeSourceProof.h_c125001dbc0d358fce5b6d14 subset_union_left,
      _root_.Prove2MeSourceProof.h_c125001dbc0d358fce5b6d14 subset_union_right⟩
  rw [measure_biUnion_eq_iSup hcnt hdir]
  refine iSup₂_le fun F hF ↦ ?_
  have hF' : ∀ s ∈ F, s ≤ t := fun s hs ↦ (hF hs).2
  calc μ (ProbabilityTheory.altSet X F a b m)
  _ = ENNReal.ofReal (μ.real (ProbabilityTheory.altSet X F a b m)) :=
    (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
  _ ≤ _ := ENNReal.ofReal_le_ofReal (_root_.Prove2MeSourceProof.h_b29460a944401e18d95b0f28 (μ := μ) hX.adapted hX.integrable
        ((_root_.Prove2MeSourceProof.h_2feff8ee96645f9a0d6c2624 (hX := hX)) t) hab hm hF')
end CountableEvents

end ProbabilityTheory


