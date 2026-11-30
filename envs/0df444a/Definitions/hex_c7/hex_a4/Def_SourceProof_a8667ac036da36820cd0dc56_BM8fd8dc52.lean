-- Prove2me | Definitions.hex_c7.hex_a4.Def_SourceProof_a8667ac036da36820cd0dc56_BM8fd8dc52
-- name    : SourceProof_a8667ac036da36820cd0dc56_BM8fd8dc52
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T04:13:30.529286+00:00
-- url     : https://prove2.me/theorems/c7a4c1e1-7486-44bf-849e-302f9d602ddb
-- title:
--   Source proof: exists modification holder i Sup
-- statement:
--   This module preserves the source proof of exists modification holder i Sup in the Kolmogorov Chentsov development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/KolmogorovChentsov.lean#L1023-L1083

import Definitions.hex_ed.hex_8a.Def_SourceProof_599fcbc0f4d20a6bda9ca785
import Definitions.hex_82.hex_f3.Def_SourceProof_6066b39ac2212789822bbd3a
import Definitions.hex_a1.hex_b9.Def_SourceProof_b2c1efe9009a6d53457dd6d7
import Definitions.hex_da.hex_1c.Def_SourceProof_b851c5e7a25b1bbd6255caf6
import Definitions.hex_01.hex_af.Def_SourceProof_f1692fb100d8a753cf24e001_BM8fd8dc52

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

theorem _root_.Prove2MeSourceProof.h_a8667ac036da36820cd0dc56 {C : ℕ → Set T} {c : ℕ → ℝ≥0∞} {p q : ℕ → ℝ} {M : ℕ → ℝ≥0}
    (hC : IsCoverWithBoundedCoveringNumber C (Set.univ : Set T) c (fun _ ↦ d))
    (hX : ∀ n, IsKolmogorovProcess X P (p n) (q n) (M n)) (hc : ∀ n, c n ≠ ∞)
    (hd_pos : 0 < d) (hdq_lt : ∀ n, d < q n) :
    ∃ Y : T → Ω → E, (∀ t, Measurable (Y t)) ∧ (∀ t, Y t =ᵐ[P] X t)
      ∧ ∀ ω t (β : ℝ≥0) (_ : 0 < β) (_ : β < ⨆ n, (q n - d) / (p n)),
        ∃ U ∈ 𝓝 t, ∃ C, HolderOnWith C β (Y · ω) U := by
  have hp_pos : ∀ n, 0 < p n := fun n ↦ (hX n).p_pos
  by_cases h_bdd : BddAbove (Set.range fun n ↦ (q n - d) / p n)
  swap
  · refine ⟨X, (hX 0).measurable, fun _ ↦ EventuallyEq.rfl, fun ω t β hβ_pos hβ_lt ↦ ?_⟩
    simp only [ciSup_of_not_bddAbove h_bdd, Real.sSup_empty] at hβ_lt
    norm_cast at hβ_lt
    exact absurd hβ_pos hβ_lt.not_gt
  have h_ratio_pos n : 0 < (q n - d) / p n := by
    have : 0 < q n - d := by bound
    specialize hp_pos n
    positivity
  let β : ℕ → ℝ≥0 := fun n ↦ ⟨(q n - d) / p n, (h_ratio_pos n).le⟩
  have hβ_pos : ∀ n, 0 < β n := fun n ↦ mod_cast h_ratio_pos n
  have h_exists := fun n ↦ _root_.Prove2MeSourceProof.h_f1692fb100d8a753cf24e001 hC (hX n) hc hd_pos (hdq_lt n)
  choose Z hZ_meas hZ_ae_eq hZ_holder hZ_limit using h_exists
  have hZ_cont n ω : Continuous fun t ↦ Z n t ω := by
    refine continuous_iff_continuousAt.mpr fun t ↦ ?_
    obtain ⟨U, hU_mem, hU⟩ := hZ_holder n ω t
    have hβ_pos_half : 0 < β n / 2 := by specialize hβ_pos n; positivity
    specialize hU (β n / 2) hβ_pos_half ?_
    · exact half_lt_self (h_ratio_pos _)
    · obtain ⟨_, h⟩ := hU
      exact (h.continuousOn hβ_pos_half).continuousAt hU_mem
  have hZ_ae_eq' n : ∀ᵐ ω ∂P, ∀ t, edist (Z n t ω) (Z 0 t ω) = 0 := by
    refine _root_.Prove2MeSourceProof.h_599fcbc0f4d20a6bda9ca785 (ae_of_all _ (hZ_cont n))
      (ae_of_all _ (hZ_cont 0)) fun t ↦ ?_
    filter_upwards [hZ_ae_eq n t, hZ_ae_eq 0 t] with ω hω₁ hω₂
    simp [hω₁, hω₂]
  rw [← ae_all_iff] at hZ_ae_eq'
  let A := {ω | ∀ n t, edist (Z n t ω) (Z 0 t ω) = 0}
  have hA : MeasurableSet A := by
    have : A = ⋂ n, {ω | ∀ t, edist (Z n t ω) (Z 0 t ω) = 0} := by ext; simp [A]
    rw [this]
    refine MeasurableSet.iInter (fun n ↦ ?_)
    refine _root_.Prove2MeSourceProof.h_6066b39ac2212789822bbd3a (hZ_cont n) (hZ_cont 0) fun t ↦ ?_
    refine _root_.Prove2MeSourceProof.h_b851c5e7a25b1bbd6255caf6 (hX n).measurable (hX 0).measurable
      (hX 0).measurablePair (hZ_limit n) (hZ_limit 0) t t
  have hA_ae : ∀ᵐ ω ∂P, ω ∈ A := hZ_ae_eq'
  classical
  let Y (t : T) (ω : Ω) : E := if ω ∈ A then Z 0 t ω else Nonempty.some inferInstance
  refine ⟨Y, fun t ↦ Measurable.ite hA (hZ_meas 0 t) (by fun_prop), fun t ↦ ?_, ?_⟩
  · filter_upwards [hA_ae, hZ_ae_eq 0 t] with ω hω hω₂
    simpa only [hω, ↓reduceIte, Y] using hω₂
  · intro ω t β₀ hβ₀_pos hβ₀_lt
    by_cases hω : ω ∈ A
    swap; · exact ⟨.univ, by simp [hω, Y, HolderOnWith]⟩
    simp only [hω, ↓reduceIte, Y]
    obtain ⟨n, hn⟩ : ∃ n, β₀ < β n := by
      rwa [lt_ciSup_iff h_bdd] at hβ₀_lt
    refine ⟨(hZ_holder n ω t).choose, (hZ_holder n ω t).choose_spec.1, ?_⟩
    obtain ⟨C, hC⟩ := (hZ_holder n ω t).choose_spec.2 β₀ hβ₀_pos hn
    refine ⟨C, ?_⟩
    refine (fun p2mMethodArg0 => _root_.Prove2MeSourceProof.h_b2c1efe9009a6d53457dd6d7 p2mMethodArg0 hC) fun s t hs ht ↦ ?_
    rw [edist_congr_right (hω n s), edist_congr_left (hω n t)]
end PseudoEMetricSpace

section EMetricSpace

variable [PseudoEMetricSpace T] [EMetricSpace E] [hE : Nonempty E]

variable [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]
  [SecondCountableTopology T]

variable [IsFiniteMeasure P]

end EMetricSpace

end ProbabilityTheory


