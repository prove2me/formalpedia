-- Prove2me | solution 1 for ProbabilityTheory.IsKolmogorovProcess.ae_iSup_rpow_edist_div_lt_top
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:22:45.15205+00:00
-- url     : https://prove2.me/submissions/f3c61a41-3c94-4ee4-acc6-0ca0dfb75328

import Definitions.hex_f6.hex_c6.Def_SourceProof_f1a502e704dca9233f05ef91
import Definitions.hex_a7.hex_db.Def_BrownianMotion_Continuity_IsKolmogorovProcess_F000_BM8fd8dc52
import Mathlib.Data.Set.FiniteExhaustion

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Kolmogorov-Chentsov theorem

-/


open MeasureTheory Filter
open Metric (HasCoveringExponent)
open scoped ENNReal NNReal Topology Asymptotics

section aux

end aux

open ProbabilityTheory

variable {T Ω E : Type*} {mΩ : MeasurableSpace Ω}
  {X : T → Ω → E} {c : ℝ≥0∞} {d p q : ℝ} {M β : ℝ≥0} {P : Measure Ω}
  {U : Set T}



variable [PseudoEMetricSpace T] [PseudoEMetricSpace E] [MeasurableSpace E] [BorelSpace E]

theorem solution
    (hT : HasCoveringExponent U c d)
    (hX : IsKolmogorovProcess X P p q M)
    (hc : c ≠ ∞) (hd_pos : 0 < d) (hdq_lt : d < q)
    (hβ_pos : 0 < β) (hβ_lt : β < (q - d) / p)
    {T' : Set T} (hT' : T'.Countable) (hT'U : T' ⊆ U) :
    ∀ᵐ ω ∂P, ⨆ (s : T') (t : T'), edist (X s ω) (X t ω) ^ p / edist s t ^ (β * p) < ∞ := by
  first
  | exact Prove2MeSourceProof.h_f1a502e704dca9233f05ef91
  | apply Prove2MeSourceProof.h_f1a502e704dca9233f05ef91 <;> assumption
