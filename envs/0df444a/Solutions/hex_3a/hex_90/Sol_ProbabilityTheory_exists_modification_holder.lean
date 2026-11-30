-- Prove2me | solution 1 for ProbabilityTheory.exists_modification_holder
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T20:31:12.285142+00:00
-- url     : https://prove2.me/submissions/21258767-7445-424b-9436-c4461a00f580

import Definitions.hex_3e.hex_af.Def_BrownianMotion_Continuity_KolmogorovChentsovInequality_F000_BM8fd8dc52
import Definitions.hex_da.hex_1b.Def_BrownianMotion_Continuity_LimitModification_F001_BM8fd8dc52
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Topology.MetricSpace.HolderNorm
import Theorems.hex_56.hex_6d.Thm_ProbabilityTheory_exists_modification_holder_u0027__u0027__p2m_ceb6b5e378b6_BM8fd8dc52


/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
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

variable [PseudoEMetricSpace T] [PseudoEMetricSpace E]

section HolderSet

end HolderSet

variable [MeasurableSpace E] [BorelSpace E] [CompleteSpace E] [hE : Nonempty E]
  [SecondCountableTopology T]

variable [IsFiniteMeasure P]
theorem solution (hT : HasCoveringExponent U c d)
    (hU : IsOpen U)
    (hX : IsAEKolmogorovProcess X P p q M)
    (hc : c ≠ ∞) (hd_pos : 0 < d) (hdq_lt : d < q) :
    ∃ Y : T → Ω → E, (∀ t, Measurable (Y t)) ∧ (∀ t ∈ U, Y t =ᵐ[P] X t)
      ∧ ∀ (β : ℝ≥0) (_ : 0 < β) (_ : β < (q - d) / p) ω, ∃ C, HolderOnWith C β (Y · ω) U := by
  obtain ⟨Y, hY_meas, hY_eq, hY_holder, _⟩ :=
    ProbabilityTheory.exists_modification_holder_u0027__u0027__p2m_ceb6b5e378b6_BM8fd8dc52 hT hU hX.IsKolmogorovProcess_mk hc hd_pos hdq_lt
  refine ⟨Y, hY_meas, fun t htU ↦ ?_, hY_holder⟩
  filter_upwards [hX.ae_eq_mk t, hY_eq t htU] with ω hω1 hω2 using hω2.trans hω1.symm
