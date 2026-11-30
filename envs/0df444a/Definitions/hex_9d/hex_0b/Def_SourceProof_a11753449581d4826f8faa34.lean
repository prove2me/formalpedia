-- Prove2me | Definitions.hex_9d.hex_0b.Def_SourceProof_a11753449581d4826f8faa34
-- name    : SourceProof_a11753449581d4826f8faa34
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T02:09:19.182143+00:00
-- url     : https://prove2.me/theorems/9d0be29d-fed0-51d2-92fc-0d30fc180186
-- title:
--   Source proof: lintegral sup rpow edist cover of dist le
-- statement:
--   This module preserves the source proof of lintegral sup rpow edist cover of dist le in the Is Kolmogorov Process development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/IsKolmogorovProcess.lean#L147-L175

import Definitions.hex_07.hex_b7.Def_BrownianMotion_Continuity_Chaining_F001_BM8fd8dc52
import Definitions.hex_d0.hex_46.Def_BrownianMotion_Continuity_HasBoundedInternalCoveringNumber_F000_BM8fd8dc52
import Definitions.hex_e6.hex_a4.Def_SourceProof_65a9098e96e36e16e883319c
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Order.CompleteLattice.Group
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Order.ConditionallyCompletePartialOrder.Indexed
import Mathlib.Probability.Process.Kolmogorov
import Mathlib.Topology.EMetricSpace.PairReduction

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

theorem _root_.Prove2MeSourceProof.h_a11753449581d4826f8faa34
    (hX : IsAEKolmogorovProcess X P p q M) {C : Finset T} {ε : ℝ≥0}
    (hC_card : #C = coveringNumber ε J)
    {c : ℝ≥0∞} :
    ∫⁻ ω, ⨆ (s : C) (t : { t : C // edist s t ≤ c}), edist (X s ω) (X t ω) ^ p ∂P
      ≤ 2 ^ (p + 1) * M * (2 * c * Nat.log2 (coveringNumber ε J).toNat) ^ q
        * coveringNumber ε J := by
  -- Trivial cases
  refine (eq_or_ne #C 0).elim (fun h => by simp_all [iSup_subtype]) (fun hC₀ => ?_)
  by_cases hC₁ : #C = 1
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hC₁
    simp [iSup_subtype, ENNReal.zero_rpow_of_pos hX.p_pos]
  -- Definition and properties of rbar
  let rbar := 1 + Nat.log2 #C
  have h₀ : #C ≤ 2 ^ rbar := by simpa [rbar, add_comm 1] using le_of_lt Nat.lt_log2_self
  have h₀' : (#C : ℝ≥0∞) ≤ 2 ^ rbar := by norm_cast
  have h₁ : rbar ≤ 2 * Nat.log2 #C := by
    suffices 1 ≤ Nat.log2 #C by omega
    rw [Nat.le_log2] <;> omega
  refine (_root_.Prove2MeSourceProof.h_65a9098e96e36e16e883319c hX h₀').trans ?_
  simp only [← hC_card, ENat.toNat_natCast, ENat.toENNReal_coe]
  calc 2 ^ p * 2 * #C * M * (c * rbar) ^ q = 2 ^ (p + 1) * M * (c * rbar) ^ q * #C := ?_
    _ ≤ 2 ^ (p + 1) * M * (2 * c * Nat.log2 #C) ^ q * #C := ?_
  · rw [ENNReal.rpow_add _ _ (by norm_num) (by norm_num), ENNReal.rpow_one]
    ring
  · rw [mul_comm 2 c, mul_assoc c 2]
    gcongr
    · exact hX.q_pos.le
    · norm_cast
end FirstTerm

section SecondTerm

variable {J : Set T} {C : ℕ → Finset T} {ε : ℕ → ℝ≥0} {j k m : ℕ}

end SecondTerm

section Together

variable {M : ℝ≥0} {d p q : ℝ} {J : Set T} {c : ℝ≥0∞} {δ : ℝ≥0}

end Together

end ProbabilityTheory


