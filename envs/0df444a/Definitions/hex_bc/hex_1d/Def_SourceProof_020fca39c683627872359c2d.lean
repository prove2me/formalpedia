-- Prove2me | Definitions.hex_bc.hex_1d.Def_SourceProof_020fca39c683627872359c2d
-- name    : SourceProof_020fca39c683627872359c2d
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T03:04:58.602867+00:00
-- url     : https://prove2.me/theorems/bc1ddb85-13c3-46c5-ad3a-ae43dede8b90
-- title:
--   Source proof: is Limit Of Indicator holder Modification
-- statement:
--   This module preserves the source proof of is Limit Of Indicator holder Modification in the Kolmogorov Chentsov development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/KolmogorovChentsov.lean#L441-L455

import Definitions.hex_1f.hex_9e.Def_BrownianMotion_Continuity_KolmogorovChentsov_F001_BM8fd8dc52
import Definitions.hex_5c.hex_0a.Def_SourceProof_24a06a6c44c4d195f4284f3c
import Definitions.hex_8c.hex_ba.Def_SourceProof_4996c5cbc260179acd81970e
import Definitions.hex_c3.hex_3b.Def_SourceProof_987074f3d9f7eaef16f529d0
import Definitions.hex_0c.hex_45.Def_SourceProof_e55e9c80b4d0fd8aa4de7691
import Definitions.hex_0c.hex_a9.Def_SourceProof_e6a3bf91c9711dfd6a7c7858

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

end HolderSet

variable [MeasurableSpace E] [BorelSpace E] [CompleteSpace E] [hE : Nonempty E]
  [SecondCountableTopology T]

theorem _root_.Prove2MeSourceProof.h_020fca39c683627872359c2d
    (hT : HasCoveringExponent U c d) [DecidablePred (· ∈ U)] (hU : IsOpen U)
    (hX : IsKolmogorovProcess X P p q M)
    (hc : c ≠ ∞) (hd_pos : 0 < d) (hdq_lt : d < q) (hβ_pos : 0 < β) (hβ_lt : β < (q - d) / p) :
    IsLimitOfIndicator (holderModification X β p U) X P U := by
  let A := ProbabilityTheory.holderSet X (denseCountable T) p β U
  have hA_meas : MeasurableSet A := (_root_.Prove2MeSourceProof.h_987074f3d9f7eaef16f529d0 (hX := hX)) _root_.Prove2MeSourceProof.h_e6a3bf91c9711dfd6a7c7858
  have hA_ae : ∀ᵐ ω ∂P, ω ∈ A := _root_.Prove2MeSourceProof.h_e55e9c80b4d0fd8aa4de7691 hT hX hc hd_pos hdq_lt hβ_pos hβ_lt
    _root_.Prove2MeSourceProof.h_e6a3bf91c9711dfd6a7c7858
  refine ⟨A, hA_meas, hA_ae, fun t htU ω hω ↦ ?_, fun t htU ω ↦ ?_, fun t htUc ω ↦ ?_⟩
  · exact _root_.Prove2MeSourceProof.h_24a06a6c44c4d195f4284f3c hT hU hX.p_pos hβ_pos _root_.Prove2MeSourceProof.h_4996c5cbc260179acd81970e
      hω t htU
  · simp only [ProbabilityTheory.holderModification, htU, ↓reduceIte, Dense.extend, IsDenseInducing.extend, A]
    exact edist_self _
  · simp [ProbabilityTheory.holderModification, htUc]
variable [IsFiniteMeasure P]

end PseudoEMetricSpace

section EMetricSpace

variable [PseudoEMetricSpace T] [EMetricSpace E] [hE : Nonempty E]

variable [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]
  [SecondCountableTopology T]

variable [IsFiniteMeasure P]

end EMetricSpace

end ProbabilityTheory


