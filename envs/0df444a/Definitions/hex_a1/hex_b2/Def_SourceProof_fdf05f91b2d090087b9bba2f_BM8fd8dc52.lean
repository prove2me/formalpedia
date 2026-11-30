-- Prove2me | Definitions.hex_a1.hex_b2.Def_SourceProof_fdf05f91b2d090087b9bba2f_BM8fd8dc52
-- name    : SourceProof_fdf05f91b2d090087b9bba2f_BM8fd8dc52
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T04:31:37.339369+00:00
-- url     : https://prove2.me/theorems/a1b2b796-db95-5360-bc9d-c15d36751333
-- title:
--   Source proof: exists modification holder i Sup
-- statement:
--   This module preserves the source proof of exists modification holder i Sup in the Kolmogorov Chentsov development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/KolmogorovChentsov.lean#L1085-L1106

import Definitions.hex_3e.hex_af.Def_BrownianMotion_Continuity_KolmogorovChentsovInequality_F000_BM8fd8dc52
import Definitions.hex_da.hex_1b.Def_BrownianMotion_Continuity_LimitModification_F001_BM8fd8dc52
import Definitions.hex_c7.hex_a4.Def_SourceProof_a8667ac036da36820cd0dc56_BM8fd8dc52
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Topology.MetricSpace.HolderNorm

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

theorem _root_.Prove2MeSourceProof.h_fdf05f91b2d090087b9bba2f {C : ℕ → Set T} {c : ℕ → ℝ≥0∞} {p q : ℕ → ℝ} {M : ℕ → ℝ≥0}
    (hC : IsCoverWithBoundedCoveringNumber C (Set.univ : Set T) c (fun _ ↦ d))
    (hX : ∀ n, IsAEKolmogorovProcess X P (p n) (q n) (M n)) (hc : ∀ n, c n ≠ ∞)
    (hd_pos : 0 < d) (hdq_lt : ∀ n, d < q n) :
    ∃ Y : T → Ω → E, (∀ t, Measurable (Y t)) ∧ (∀ t, Y t =ᵐ[P] X t)
      ∧ ∀ ω t (β : ℝ≥0) (_ : 0 < β) (_ : β < ⨆ n, (q n - d) / (p n)),
        ∃ U ∈ 𝓝 t, ∃ C, HolderOnWith C β (Y · ω) U := by
  let X' := (hX 0).mk X
  have hX' : ∀ n, IsKolmogorovProcess X' P (p n) (q n) (M n) := fun n ↦ by
    constructor
    · exact fun s t ↦ (hX 0).IsKolmogorovProcess_mk.measurablePair s t
    · intro s t
      have h_le := (hX n).kolmogorovCondition s t
      refine le_trans (le_of_eq ?_) h_le
      refine lintegral_congr_ae ?_
      filter_upwards [(hX 0).ae_eq_mk s, (hX 0).ae_eq_mk t] with ω hω1 hω2 using by rw [hω1, hω2]
    · exact (hX n).p_pos
    · exact (hX n).q_pos
  obtain ⟨Y, hY_meas, hY_eq, hY_holder⟩ :=
    _root_.Prove2MeSourceProof.h_a8667ac036da36820cd0dc56 hC hX' hc hd_pos hdq_lt
  refine ⟨Y, hY_meas, fun t ↦ ?_, hY_holder⟩
  filter_upwards [ (hX 0).ae_eq_mk t, hY_eq t] with ω hω1 hω2 using hω2.trans hω1.symm
end PseudoEMetricSpace

section EMetricSpace

variable [PseudoEMetricSpace T] [EMetricSpace E] [hE : Nonempty E]

variable [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]
  [SecondCountableTopology T]

variable [IsFiniteMeasure P]

end EMetricSpace

end ProbabilityTheory


