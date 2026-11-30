-- Prove2me | solution 1 for ProbabilityTheory.lintegral_sup_rpow_edist_le_sum_rpow
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:42:16.481055+00:00
-- url     : https://prove2.me/submissions/434d977b-3f5d-4177-af90-806fee1ce61e

import Definitions.hex_d1.hex_5d.Def_SourceProof_29c3ab16580d7aecc385c39f
import Definitions.hex_07.hex_b7.Def_BrownianMotion_Continuity_Chaining_F001_BM8fd8dc52
import Definitions.hex_d0.hex_46.Def_BrownianMotion_Continuity_HasBoundedInternalCoveringNumber_F000_BM8fd8dc52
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


open MeasureTheory Metric
open scoped ENNReal NNReal Finset

section Aux

end Aux

open ProbabilityTheory

variable {T Ω E : Type*} [PseudoEMetricSpace T] {mΩ : MeasurableSpace Ω}
  [PseudoEMetricSpace E]
  {p q : ℝ} {M : ℝ≥0} {P : Measure Ω} {X : T → Ω → E}

section Measurability

variable [MeasurableSpace E] [BorelSpace E]

end Measurability

section FirstTerm

variable {J : Set T}

end FirstTerm



variable {J : Set T} {C : ℕ → Finset T} {ε : ℕ → ℝ≥0} {j k m : ℕ}

theorem solution (hp : 1 ≤ p) (hX : IsAEKolmogorovProcess X P p q M)
    (hm : m ≤ k) :
    ∫⁻ ω, ⨆ (t : C k), edist (X t ω) (X (chainingSeq C t k m) ω) ^ p ∂P
      ≤ (∑ i ∈ Finset.range (k - m), (∫⁻ ω, ⨆ (t : C k),
        edist (X (chainingSeq C t k (m + i)) ω)
          (X (chainingSeq C t k (m + i + 1)) ω) ^ p ∂P) ^ (1 / p)) ^ p := by
  first
  | exact Prove2MeSourceProof.h_29c3ab16580d7aecc385c39f
  | apply Prove2MeSourceProof.h_29c3ab16580d7aecc385c39f <;> assumption
