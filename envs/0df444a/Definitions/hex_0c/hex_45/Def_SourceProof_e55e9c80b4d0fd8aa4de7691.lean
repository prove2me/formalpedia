-- Prove2me | Definitions.hex_0c.hex_45.Def_SourceProof_e55e9c80b4d0fd8aa4de7691
-- name    : SourceProof_e55e9c80b4d0fd8aa4de7691
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T02:59:26.562425+00:00
-- url     : https://prove2.me/theorems/0c454ac2-b032-4def-ac6c-8d9e1decbe20
-- title:
--   Source proof: ae mem holder Set
-- statement:
--   This module preserves the source proof of ae mem holder Set in the Kolmogorov Chentsov development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/KolmogorovChentsov.lean#L379-L395

import Definitions.hex_10.hex_4d.Def_BrownianMotion_Continuity_KolmogorovChentsov_F000_BM8fd8dc52
import Definitions.hex_f6.hex_c6.Def_SourceProof_f1a502e704dca9233f05ef91

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Kolmogorov-Chentsov theorem

-/

@[expose] public section

open MeasureTheory Filter
open Metric (HasCoveringExponent)
open scoped ENNReal NNReal Topology Asymptotics

section aux

end aux

namespace ProbabilityTheory

variable {T Ω E : Type*} {mΩ : MeasurableSpace Ω}
  {X : T → Ω → E} {c : ℝ≥0∞} {d p q : ℝ} {M β : ℝ≥0} {P : Measure Ω}
  {U : Set T}

section PseudoEMetricSpace

variable [PseudoEMetricSpace T] [PseudoEMetricSpace E]

section HolderSet

theorem _root_.Prove2MeSourceProof.h_e55e9c80b4d0fd8aa4de7691 [MeasurableSpace E] [BorelSpace E]
    (hT : HasCoveringExponent U c d) (hX : IsKolmogorovProcess X P p q M)
    (hc : c ≠ ∞) (hd_pos : 0 < d) (hdq_lt : d < q) (hβ_pos : 0 < β) (hβ_lt : β < (q - d) / p)
    {T' : Set T} (hT'_countable : T'.Countable) :
    ∀ᵐ ω ∂P, ω ∈ holderSet X T' p β U := by
  have : Countable T' := hT'_countable
  have hT'U : (T' ∩ U).Countable := hT'_countable.mono Set.inter_subset_left
  have : Countable (T' ∩ U : Set T) := hT'U
  have h_ae_zero : ∀ᵐ ω ∂P, ∀ (s t : (T' ∩ U : Set T)),
      edist s t = 0 → edist (X s ω) (X t ω) = 0 := by
    simp_rw [ae_all_iff]
    exact fun s t hst ↦ hX.IsAEKolmogorovProcess.edist_eq_zero hst
  let C ω := ⨆ (s : (T' ∩ U : Set T)) (t : (T' ∩ U : Set T)),
    edist (X s ω) (X t ω) ^ p / edist s t ^ (β * p)
  have hC_lt_top : ∀ᵐ ω ∂P, C ω < ∞ :=
    (fun p2mMethodArg0 => _root_.Prove2MeSourceProof.h_f1a502e704dca9233f05ef91 p2mMethodArg0 hX) hT hc hd_pos hdq_lt hβ_pos hβ_lt hT'U Set.inter_subset_right
  filter_upwards [hC_lt_top, h_ae_zero] with ω hω₁ hω₂ using ⟨hω₁, hω₂⟩
end HolderSet

variable [MeasurableSpace E] [BorelSpace E] [CompleteSpace E] [hE : Nonempty E]
  [SecondCountableTopology T]

variable [IsFiniteMeasure P]

end PseudoEMetricSpace

section EMetricSpace

variable [PseudoEMetricSpace T] [EMetricSpace E] [hE : Nonempty E]

variable [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]
  [SecondCountableTopology T]

variable [IsFiniteMeasure P]

end EMetricSpace

end ProbabilityTheory


