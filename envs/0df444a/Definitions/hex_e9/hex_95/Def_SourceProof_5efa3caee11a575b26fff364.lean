-- Prove2me | Definitions.hex_e9.hex_95.Def_SourceProof_5efa3caee11a575b26fff364
-- name    : SourceProof_5efa3caee11a575b26fff364
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T02:09:12.736992+00:00
-- url     : https://prove2.me/theorems/e995e1a5-4540-50ba-ae40-978c3364d56e
-- title:
--   Source proof: lintegral sup rpow edist le sum of le one
-- statement:
--   This module preserves the source proof of lintegral sup rpow edist le sum of le one in the Is Kolmogorov Process development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/IsKolmogorovProcess.lean#L435-L445

import Definitions.hex_07.hex_b7.Def_BrownianMotion_Continuity_Chaining_F001_BM8fd8dc52
import Definitions.hex_d0.hex_46.Def_BrownianMotion_Continuity_HasBoundedInternalCoveringNumber_F000_BM8fd8dc52
import Definitions.hex_fc.hex_81.Def_SourceProof_73dbacc811ad882d5fd5ac52
import Definitions.hex_0e.hex_d4.Def_SourceProof_d37cb225524a45cd7fc654e6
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

end FirstTerm

section SecondTerm

variable {J : Set T} {C : ℕ → Finset T} {ε : ℕ → ℝ≥0} {j k m : ℕ}

theorem _root_.Prove2MeSourceProof.h_5efa3caee11a575b26fff364 (hp : p ≤ 1)
    (hX : IsAEKolmogorovProcess X P p q M)
    (hC : ∀ n, IsCover (ε n) J (C n)) (hC_subset : ∀ n, (C n : Set T) ⊆ J) (hm : m ≤ k) :
    ∫⁻ ω, ⨆ (t : C k), edist (X t ω) (X (chainingSeq C t k m) ω) ^ p ∂P
      ≤ M * ∑ i ∈ Finset.range (k - m), #(C (m + i + 1)) * (ε (m + i) : ℝ≥0∞) ^ q := by
  refine (_root_.Prove2MeSourceProof.h_73dbacc811ad882d5fd5ac52 hp hX hm).trans ?_
  rw [Finset.mul_sum]
  gcongr with i hi
  refine (_root_.Prove2MeSourceProof.h_d37cb225524a45cd7fc654e6 hX hC hC_subset ?_).trans_eq (by ring)
  simp only [Finset.mem_range] at hi
  omega
end SecondTerm

section Together

variable {M : ℝ≥0} {d p q : ℝ} {J : Set T} {c : ℝ≥0∞} {δ : ℝ≥0}

end Together

end ProbabilityTheory


