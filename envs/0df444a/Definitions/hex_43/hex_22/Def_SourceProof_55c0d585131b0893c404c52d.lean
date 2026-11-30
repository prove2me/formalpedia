-- Prove2me | Definitions.hex_43.hex_22.Def_SourceProof_55c0d585131b0893c404c52d
-- name    : SourceProof_55c0d585131b0893c404c52d
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T03:25:25.8729+00:00
-- url     : https://prove2.me/theorems/4322f190-3aa5-59e7-a958-e5f034092f36
-- title:
--   Source proof: exists modification holder aux
-- statement:
--   This module preserves the source proof of exists modification holder aux in the Kolmogorov Chentsov development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/KolmogorovChentsov.lean#L735-L761

import Definitions.hex_7f.hex_29.Def_SourceProof_397325049a08568ca104f71c
import Definitions.hex_9a.hex_6b.Def_SourceProof_835d3e0c610f0079fef51c8d
import Definitions.hex_a1.hex_b9.Def_SourceProof_b2c1efe9009a6d53457dd6d7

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

variable [IsFiniteMeasure P]

theorem _root_.Prove2MeSourceProof.h_55c0d585131b0893c404c52d (hT : HasCoveringExponent U c d)
    (hU : IsOpen U)
    (hX : IsKolmogorovProcess X P p q M)
    (hc : c ≠ ∞) (hd_pos : 0 < d) (hdq_lt : d < q)
    (hβ_pos : 0 < β) (hβ_lt : β < (q - d) / p) :
    ∃ Y : T → Ω → E, (∀ t, Measurable (Y t)) ∧ (∀ t ∈ U, Y t =ᵐ[P] X t) ∧
      (∀ ω, ∃ C : ℝ≥0, HolderOnWith C β (Y · ω) U) ∧ IsLimitOfIndicator Y X P U := by
  obtain ⟨Y, hY_meas, hY_edist, hY_holder, hY_limit⟩ :=
    _root_.Prove2MeSourceProof.h_835d3e0c610f0079fef51c8d hT hU hX hc hd_pos hdq_lt hβ_pos hβ_lt
  obtain ⟨Z, hZ_meas, hZ_edist, hZ_eq⟩ :=
    _root_.Prove2MeSourceProof.h_397325049a08568ca104f71c hY_meas hY_edist
  refine ⟨Z, hZ_meas, hZ_eq, fun ω ↦ ?_, ?_⟩
  · specialize hY_holder ω
    obtain ⟨C, hC⟩ := hY_holder
    refine ⟨C, ?_⟩
    refine (fun p2mMethodArg0 => _root_.Prove2MeSourceProof.h_b2c1efe9009a6d53457dd6d7 p2mMethodArg0 hC) fun s t hs ht ↦ ?_
    rw [edist_congr_left (hZ_edist t ω), edist_congr_right (hZ_edist s ω)]
  · obtain ⟨A, hA_meas, hA_ae, hY_tendsto, hYU, hYUc⟩ := hY_limit
    refine ⟨A, hA_meas, hA_ae, hY_tendsto, fun t htU ω ↦ ?_, fun t htU ω ↦ ?_⟩
    · specialize hYU t htU ω
      refine le_antisymm ?_ zero_le
      refine (edist_triangle _ (Y t ω) _).trans ?_
      simpa [hZ_edist]
    · specialize hYUc t htU ω
      refine le_antisymm ?_ zero_le
      refine (edist_triangle _ (Y t ω) _).trans ?_
      simpa [hZ_edist]
end PseudoEMetricSpace

section EMetricSpace

variable [PseudoEMetricSpace T] [EMetricSpace E] [hE : Nonempty E]

variable [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]
  [SecondCountableTopology T]

variable [IsFiniteMeasure P]

end EMetricSpace

end ProbabilityTheory


