-- Prove2me | Definitions.hex_d3.hex_43.Def_SourceProof_ceb6b5e378b6876adb54ceee_BM8fd8dc52
-- name    : SourceProof_ceb6b5e378b6876adb54ceee_BM8fd8dc52
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T03:33:15.570806+00:00
-- url     : https://prove2.me/theorems/d343c072-5530-4c98-b42f-0cf4098bd7f4
-- title:
--   Source proof: exists modification holder
-- statement:
--   This module preserves the source proof of exists modification holder in the Kolmogorov Chentsov development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/KolmogorovChentsov.lean#L806-L875

import Definitions.hex_1c.hex_a0.Def_SourceProof_11bb60daeeb4a4b137b43a03_BM8fd8dc52
import Definitions.hex_a6.hex_c6.Def_SourceProof_440795d18e40286a66795f61_BM8fd8dc52
import Definitions.hex_43.hex_22.Def_SourceProof_55c0d585131b0893c404c52d
import Definitions.hex_00.hex_66.Def_SourceProof_983c2ef736e42274b1b3ac6e
import Definitions.hex_da.hex_1c.Def_SourceProof_b851c5e7a25b1bbd6255caf6
import Definitions.hex_46.hex_05.Def_SourceProof_c6dad7fb9f5b1d6233b8cb2c
import Definitions.hex_19.hex_9e.Def_SourceProof_f011298829b01d4d413ab36f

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

theorem _root_.Prove2MeSourceProof.h_ceb6b5e378b6876adb54ceee (hT : HasCoveringExponent U c d)
    (hU : IsOpen U)
    (hX : IsKolmogorovProcess X P p q M)
    (hc : c ≠ ∞) (hd_pos : 0 < d) (hdq_lt : d < q) :
    ∃ Y : T → Ω → E, (∀ t, Measurable (Y t)) ∧ (∀ t ∈ U, Y t =ᵐ[P] X t) ∧
      (∀ (β : ℝ≥0), 0 < β → β < (q - d) / p → ∀ ω, ∃ C, HolderOnWith C β (Y · ω) U) ∧
      IsLimitOfIndicator Y X P U := by
  have h_ratio_pos : 0 < (q - d) / p := by
    have : 0 < p := hX.p_pos
    bound
  obtain ⟨β', hβ'_mono, hβ'_mem, hβ'_tendsto⟩ := exists_seq_strictMono_tendsto' h_ratio_pos
  let β : ℕ → ℝ≥0 := fun n ↦ ⟨β' n, (hβ'_mem n).1.le⟩
  have hβ_pos : ∀ n, 0 < β n := fun n ↦ mod_cast (hβ'_mem n).1
  obtain ⟨T', hT'_countable, hT'_dense⟩ := TopologicalSpace.exists_countable_dense T
  classical
  have := fun n ↦ _root_.Prove2MeSourceProof.h_55c0d585131b0893c404c52d hT hU hX hc hd_pos hdq_lt
    (hβ_pos n) (mod_cast (hβ'_mem n).2)
  choose Z hZ_meas hZ_ae_eq hZ_holder hZ_isLimit using this
  have hZ_ae_eq' n : ∀ᵐ ω ∂P, ∀ t ∈ U, edist (Z n t ω) (Z 0 t ω) = 0 := by
    refine _root_.Prove2MeSourceProof.h_983c2ef736e42274b1b3ac6e hU
      (ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun ω ↦ ?_) ?_
    · obtain ⟨_, h⟩ := hZ_holder n ω
      exact h.continuousOn (hβ_pos n)
    · obtain ⟨_, h⟩ := hZ_holder 0 ω
      exact h.continuousOn (hβ_pos 0)
    · intro t htU
      filter_upwards [hZ_ae_eq n t htU, hZ_ae_eq 0 t htU] with ω hω₁ hω₂
      simp [hω₁, hω₂]
  rw [← ae_all_iff] at hZ_ae_eq'
  let A := {ω | ∀ n t, t ∈ U → edist (Z n t ω) (Z 0 t ω) = 0}
  have hA : MeasurableSet A := by
    have : A = ⋂ n, {ω | ∀ t, t ∈ U → edist (Z n t ω) (Z 0 t ω) = 0} := by ext; simp [A]
    rw [this]
    refine MeasurableSet.iInter (fun n ↦ ?_)
    refine _root_.Prove2MeSourceProof.h_440795d18e40286a66795f61 hU (fun ω ↦ ?_) (fun ω ↦ ?_)
      fun t ↦ ?_
    · obtain ⟨_, h⟩ := hZ_holder n ω
      exact h.continuousOn (hβ_pos n)
    · obtain ⟨_, h⟩ := hZ_holder 0 ω
      exact h.continuousOn (hβ_pos 0)
    · refine _root_.Prove2MeSourceProof.h_b851c5e7a25b1bbd6255caf6 hX.measurable hX.measurable
        hX.measurablePair (hZ_isLimit n) (hZ_isLimit 0) t t
  have hA_ae : ∀ᵐ ω ∂P, ω ∈ A := hZ_ae_eq'
  classical
  let Y (t : T) (ω : Ω) : E := ProbabilityTheory.indicatorProcess (Z 0) A t ω
  classical
  refine ⟨Y, fun t ↦ Measurable.ite hA (hZ_meas 0 t) (by fun_prop), fun t htU ↦ ?_, ?_, ?_⟩
  · filter_upwards [hA_ae, hZ_ae_eq 0 t htU] with ω hω hω₂
    simpa only [hω, ↓reduceIte, Y, _root_.Prove2MeSourceProof.h_f011298829b01d4d413ab36f] using hω₂
  · intro β₀ hβ₀_pos hβ₀_lt ω
    by_cases hω : ω ∈ A
    swap; · simp [hω, Y, HolderOnWith]
    simp only [hω, ↓reduceIte, Y, _root_.Prove2MeSourceProof.h_f011298829b01d4d413ab36f]
    obtain ⟨n, hn⟩ : ∃ n, β₀ < β n := by
      obtain ⟨n, hn⟩ : ∃ n, β₀ < β' n := (Tendsto.eventually_const_lt hβ₀_lt hβ'_tendsto).exists
      exact ⟨n, mod_cast hn⟩
    suffices ∃ C, HolderOnWith C (β n) (fun x ↦ Z 0 x ω) U by
      obtain ⟨C, hC⟩ := this
      refine _root_.Prove2MeSourceProof.h_c6dad7fb9f5b1d6233b8cb2c hC hn.le (C' := (Metric.ediam U).toNNReal) ?_
      have h_diam : Metric.ediam U < ∞ := hT.ediam_lt_top
      rw [ENNReal.coe_toNNReal h_diam.ne]
      exact fun x hx y hy ↦ Metric.edist_le_ediam_of_mem hx hy
    simp only [Set.mem_ofPred_eq, A] at hω
    obtain ⟨C, hC⟩ := hZ_holder n ω
    refine ⟨C, fun s hs t ht ↦ ?_⟩
    specialize hC s hs t ht
    simp only
    rw [← edist_congr_left (hω n t ht), ← edist_congr_right (hω n s hs)]
    exact hC
  · exact _root_.Prove2MeSourceProof.h_11bb60daeeb4a4b137b43a03 (hZ_isLimit 0) A hA hA_ae
end PseudoEMetricSpace

section EMetricSpace

variable [PseudoEMetricSpace T] [EMetricSpace E] [hE : Nonempty E]

variable [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]
  [SecondCountableTopology T]

variable [IsFiniteMeasure P]

end EMetricSpace

end ProbabilityTheory


