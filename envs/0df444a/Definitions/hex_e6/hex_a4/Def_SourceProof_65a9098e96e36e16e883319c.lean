-- Prove2me | Definitions.hex_e6.hex_a4.Def_SourceProof_65a9098e96e36e16e883319c
-- name    : SourceProof_65a9098e96e36e16e883319c
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T02:05:35.365134+00:00
-- url     : https://prove2.me/theorems/e6a4052c-99c2-4236-bc0c-1e6c50a37e06
-- title:
--   Source proof: lintegral sup rpow edist le card mul rpow of dist le
-- statement:
--   This module preserves the source proof of lintegral sup rpow edist le card mul rpow of dist le in the Is Kolmogorov Process development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/IsKolmogorovProcess.lean#L114-L141

import Definitions.hex_08.hex_ba.Def_SourceProof_d3b4227567db9d6d1f380ade

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Stochastic processes satisfying the Kolmogorov condition

-/

@[expose] public section

open MeasureTheory Metric
open scoped ENNReal NNReal Finset

section Aux

end Aux

namespace ProbabilityTheory

variable {T Ω E : Type*} [PseudoEMetricSpace T] {mΩ : MeasurableSpace Ω}
  [PseudoEMetricSpace E]
  {p q : ℝ} {M : ℝ≥0} {P : Measure Ω} {X : T → Ω → E}

section Measurability

variable [MeasurableSpace E] [BorelSpace E]

end Measurability

theorem _root_.Prove2MeSourceProof.h_65a9098e96e36e16e883319c
    (hX : IsAEKolmogorovProcess X P p q M) {J : Finset T} {a c : ℝ≥0∞} {n : ℕ}
    (hJ_card : #J ≤ a ^ n) :
    ∫⁻ ω, ⨆ (s : J) (t : { t : J // edist s t ≤ c }), edist (X s ω) (X t ω) ^ p ∂P
      ≤ 2 ^ p * a * #J * M * (c * n) ^ q := by
  obtain ⟨K, ⟨-, _, hKeps, hKle⟩⟩ := EMetric.pair_reduction hJ_card c E
  calc
    _ = ∫⁻ ω, (⨆ (s : J) (t : { t : J // edist s t ≤ c}), edist (X s ω) (X t ω)) ^ p ∂P := ?_
    _ ≤ ∫⁻ ω, (2 * ⨆ p : K, edist (X p.1.1 ω) (X p.1.2 ω)) ^ p ∂P := ?_
    _ = 2 ^ p * ∫⁻ ω, (⨆ p : K, edist (X p.1.1 ω) (X p.1.2 ω)) ^ p ∂P := ?_
    _ ≤ 2 ^ p * (#K * M * (n * c) ^ q) := ?_
    _ ≤ 2 ^ p * a * #J * M * (c * n) ^ q := ?_
  · simp only [← (ENNReal.monotone_rpow_of_nonneg (le_of_lt hX.p_pos)).map_iSup_of_continuousAt
      ENNReal.continuous_rpow_const.continuousAt (by simp [hX.p_pos])]
  · gcongr with omega
    · exact hX.p_pos.le
    · apply hKle (X · omega)
  · simp only [ENNReal.mul_rpow_of_nonneg _ _ (le_of_lt hX.p_pos)]
    rw [lintegral_const_mul'']
    apply AEMeasurable.pow_const
    apply AEMeasurable.iSup (fun _ => hX.aemeasurable_edist)
  · gcongr
    simp only [(ENNReal.monotone_rpow_of_nonneg (le_of_lt hX.p_pos)).map_iSup_of_continuousAt
      ENNReal.continuous_rpow_const.continuousAt (by simp [hX.p_pos])]
    exact _root_.Prove2MeSourceProof.h_d3b4227567db9d6d1f380ade hX K (fun u hu => hKeps u.1 u.2 hu)
  · simp only [← mul_assoc]
    rw [mul_assoc _ a, mul_comm _ c]
    gcongr
section FirstTerm

variable {J : Set T}

end FirstTerm

section SecondTerm

variable {J : Set T} {C : ℕ → Finset T} {ε : ℕ → ℝ≥0} {j k m : ℕ}

end SecondTerm

section Together

variable {M : ℝ≥0} {d p q : ℝ} {J : Set T} {c : ℝ≥0∞} {δ : ℝ≥0}

end Together

end ProbabilityTheory


