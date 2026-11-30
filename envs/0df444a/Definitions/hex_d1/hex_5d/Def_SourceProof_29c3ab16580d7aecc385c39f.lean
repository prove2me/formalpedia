-- Prove2me | Definitions.hex_d1.hex_5d.Def_SourceProof_29c3ab16580d7aecc385c39f
-- name    : SourceProof_29c3ab16580d7aecc385c39f
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T02:01:21.593563+00:00
-- url     : https://prove2.me/theorems/d15df229-50ef-43e8-aafe-ad51ade237f6
-- title:
--   Source proof: lintegral sup rpow edist le sum rpow
-- statement:
--   This module preserves the source proof of lintegral sup rpow edist le sum rpow in the Is Kolmogorov Process development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/IsKolmogorovProcess.lean#L264-L281

import Definitions.hex_60.hex_d7.Def_SourceProof_207c996752776124a82ccc00
import Definitions.hex_20.hex_97.Def_SourceProof_3addbc0e1f44f08319c633ec
import Definitions.hex_2e.hex_e7.Def_SourceProof_a6022e15f8f45467f6ce2fb0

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

section FirstTerm

variable {J : Set T}

end FirstTerm

section SecondTerm

variable {J : Set T} {C : ℕ → Finset T} {ε : ℕ → ℝ≥0} {j k m : ℕ}

theorem _root_.Prove2MeSourceProof.h_29c3ab16580d7aecc385c39f (hp : 1 ≤ p) (hX : IsAEKolmogorovProcess X P p q M)
    (hm : m ≤ k) :
    ∫⁻ ω, ⨆ (t : C k), edist (X t ω) (X (chainingSeq C t k m) ω) ^ p ∂P
      ≤ (∑ i ∈ Finset.range (k - m), (∫⁻ ω, ⨆ (t : C k),
        edist (X (chainingSeq C t k (m + i)) ω)
          (X (chainingSeq C t k (m + i + 1)) ω) ^ p ∂P) ^ (1 / p)) ^ p := by
  simp only [← (ENNReal.monotone_rpow_of_nonneg hX.p_pos.le).map_iSup_of_continuousAt
    ENNReal.continuous_rpow_const.continuousAt (by simp [hX.p_pos])]
  refine le_trans ?_ (ENNReal.monotone_rpow_of_nonneg hX.p_pos.le
    (_root_.Prove2MeSourceProof.h_207c996752776124a82ccc00
      (fun _ _ => AEMeasurable.iSup (fun _ => hX.aemeasurable_edist)) hp))
  dsimp only
  rw [one_div, ENNReal.rpow_inv_rpow (by bound)]
  gcongr with ω
  simp only [Finset.sum_apply]
  refine le_trans ?_ (_root_.Prove2MeSourceProof.h_a6022e15f8f45467f6ce2fb0 _)
  gcongr
  exact _root_.Prove2MeSourceProof.h_3addbc0e1f44f08319c633ec (X · ω) hm
end SecondTerm

section Together

variable {M : ℝ≥0} {d p q : ℝ} {J : Set T} {c : ℝ≥0∞} {δ : ℝ≥0}

end Together

end ProbabilityTheory


