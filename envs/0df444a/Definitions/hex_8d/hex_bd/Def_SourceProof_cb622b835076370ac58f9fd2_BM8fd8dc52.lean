-- Prove2me | Definitions.hex_8d.hex_bd.Def_SourceProof_cb622b835076370ac58f9fd2_BM8fd8dc52
-- name    : SourceProof_cb622b835076370ac58f9fd2_BM8fd8dc52
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T02:42:35.930503+00:00
-- url     : https://prove2.me/theorems/8dbd4c8f-3ebc-414d-a268-ba4cde593a36
-- title:
--   Source proof: finite set bound of edist le
-- statement:
--   This module preserves the source proof of finite set bound of edist le in the Is Kolmogorov Process development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/IsKolmogorovProcess.lean#L1007-L1038

import Definitions.hex_a7.hex_db.Def_BrownianMotion_Continuity_IsKolmogorovProcess_F000_BM8fd8dc52
import Definitions.hex_8d.hex_89.Def_SourceProof_076e0ed6a50324520d425fcf_BM8fd8dc52
import Definitions.hex_d8.hex_bd.Def_SourceProof_c0c43a13c8400b1918cd8049_BM8fd8dc52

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

end SecondTerm

section Together

variable {M : ℝ≥0} {d p q : ℝ} {J : Set T} {c : ℝ≥0∞} {δ : ℝ≥0}

theorem _root_.Prove2MeSourceProof.h_cb622b835076370ac58f9fd2 (hJ : HasCoveringExponent J c d)
    (hJ_finite : J.Finite) (hX : IsAEKolmogorovProcess X P p q M) (hc : c ≠ ∞)
    (hd_pos : 0 < d) (hdq_lt : d < q) (hδ : δ ≠ 0) :
    ∫⁻ ω, ⨆ (s : J) (t : { t : J // edist s t ≤ δ }), edist (X s ω) (X t ω) ^ p ∂P
      ≤ 2 ^ (2 * p + 4 * q + 1) * M * c * δ ^ (q - d)
        * (4 ^ d * (ENNReal.ofReal (Real.logb 2 (c.toReal * 4 ^ d * δ.toReal⁻¹ ^ d))) ^ q
            + Cp d p q) := by
  by_cases hδ_le : δ / 4 ≤ Metric.ediam J
  · exact _root_.Prove2MeSourceProof.h_c0c43a13c8400b1918cd8049 hJ hJ_finite hX hc hd_pos hdq_lt hδ hδ_le
  refine (_root_.Prove2MeSourceProof.h_076e0ed6a50324520d425fcf hJ hJ_finite hX hd_pos hdq_lt ?_).trans ?_
  · exact (not_le.mp hδ_le).le
  have hX.q_pos_pos : 0 < q := hd_pos.trans hdq_lt
  calc 4 ^ p * 2 ^ q * ↑M * c * δ ^ (q - d) * ProbabilityTheory.Cp d p q
  _ ≤ 2 ^ (2 * p + 4 * q + 1) * ↑M * c * δ ^ (q - d) * ProbabilityTheory.Cp d p q := by
    gcongr
    rw [ENNReal.rpow_add _ _ (by positivity) (by simp),
      ENNReal.rpow_add _ _ (by positivity) (by simp), mul_assoc, ENNReal.rpow_one, ENNReal.rpow_mul]
    gcongr
    · exact hX.p_pos.le
    · norm_num
    calc (2 : ℝ≥0∞) ^ q
    _ ≤ 2 ^ (4 * q + 1) := by
      gcongr
      · norm_cast
      · linarith
    _ = 2 ^ (4 * q) * 2 := by
      rw [ENNReal.rpow_add _ _ (by positivity) (by simp), ENNReal.rpow_one]
  _ ≤ 2 ^ (2 * p + 4 * q + 1) * ↑M * c * δ ^ (q - d) *
      (4 ^ d * (ENNReal.ofReal (Real.logb 2 (c.toReal * 4 ^ d * δ.toReal⁻¹ ^ d))) ^ q
      + ProbabilityTheory.Cp d p q) := by
    rw [mul_add]
    exact le_add_self
end Together

end ProbabilityTheory


