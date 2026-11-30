-- Prove2me | Definitions.hex_17.hex_da.Def_SourceProof_98b13cfd65b58586aa6d2f43_BM8fd8dc52
-- name    : SourceProof_98b13cfd65b58586aa6d2f43_BM8fd8dc52
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T02:04:00.523719+00:00
-- url     : https://prove2.me/theorems/17da0f66-c243-44b6-8d46-f83ed3200265
-- title:
--   Source proof: measure exists abs gt le
-- statement:
--   This module preserves the source proof of measure exists abs gt le in the Maximal Inequality development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Quasimartingale/MaximalInequality.lean#L817-L843

import Definitions.hex_28.hex_6e.Def_SourceProof_2feff8ee96645f9a0d6c2624
import Definitions.hex_9f.hex_93.Def_SourceProof_43f1d351fc8089295565fd5b_BM8fd8dc52
import Definitions.hex_e2.hex_84.Def_SourceProof_8ffa10c18e9404a9cebc3995
import Definitions.hex_12.hex_de.Def_SourceProof_b01829cc98783c59a89aeb9c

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

theorem _root_.Prove2MeSourceProof.h_98b13cfd65b58586aa6d2f43 [IsFiniteMeasure μ] {ε : ℝ}
    (hX : IsRealQuasimartingale 𝓕 X μ) (hε : 0 < ε) (hT : T.Countable) :
    μ {ω | ∃ s ∈ T ∩ Set.Iic t, ε < |X s ω|}
      ≤ ENNReal.ofReal (2 * (variationBound X 𝓕 μ t + ∫ ω, |X t ω - X ⊥ ω| ∂μ + ∫ ω, |X ⊥ ω| ∂μ
          + ∫ ω, |X t ω| ∂μ) / ε) := by
  have : {ω | ∃ s ∈ T ∩ Set.Iic t, ε < |X s ω|} =
      ⋃ F ∈ {F : Finset ι | ↑F ⊆ T ∩ Set.Iic t}, {ω | ∃ s ∈ F, ε < |X s ω|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.subset_inter_iff, Set.mem_iUnion, exists_prop]
    refine ⟨fun ⟨s, hsT, hs⟩ ↦ ?_, fun ⟨F, hF, ⟨s, hsT, hs⟩⟩ ↦ ?_⟩
    · exact ⟨{s}, by grind, by grind⟩
    · exact ⟨s, by grind, by grind⟩
  rw [this]
  have hcnt : {F : Finset ι | ↑F ⊆ T ∩ Set.Iic t}.Countable :=
    _root_.Prove2MeSourceProof.h_8ffa10c18e9404a9cebc3995 (hT.mono Set.inter_subset_left)
  have hdir : DirectedOn (Function.onFun (· ⊆ ·) fun F : Finset ι ↦ {ω | ∃ s ∈ F, ε < |X s ω|})
      {F : Finset ι | ↑F ⊆ T ∩ Set.Iic t} :=
    fun F₁ h₁ F₂ h₂ ↦ ⟨F₁ ∪ F₂, by grind, by grind, by grind⟩
  rw [measure_biUnion_eq_iSup hcnt hdir]
  refine iSup₂_le fun F hF ↦ ?_
  have hF' : ∀ s ∈ F, s ≤ t := fun s hs ↦ (hF hs).2
  calc μ {ω | ∃ s ∈ F, ε < |X s ω|}
      = ENNReal.ofReal (μ.real {ω | ∃ s ∈ F, ε < |X s ω|}) :=
        (ENNReal.ofReal_toReal (measure_ne_top μ _)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal
        (_root_.Prove2MeSourceProof.h_43f1d351fc8089295565fd5b (μ := μ) (_root_.Prove2MeSourceProof.h_b01829cc98783c59a89aeb9c (hX := hX)) hX.integrable
          ((_root_.Prove2MeSourceProof.h_2feff8ee96645f9a0d6c2624 (hX := hX)) t) hε hF')
end CountableEvents

end ProbabilityTheory


