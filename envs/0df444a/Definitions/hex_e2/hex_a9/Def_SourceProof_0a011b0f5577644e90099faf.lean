-- Prove2me | Definitions.hex_e2.hex_a9.Def_SourceProof_0a011b0f5577644e90099faf
-- name    : SourceProof_0a011b0f5577644e90099faf
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:59:12.297849+00:00
-- url     : https://prove2.me/theorems/e2a9246a-2e4a-5499-b491-0b86ea3138f4
-- title:
--   Source proof: rpow of nonneg
-- statement:
--   This module preserves the source proof of rpow of nonneg in the Kolmogorov Chentsov Inequality development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/KolmogorovChentsovInequality.lean#L24-L36

import Definitions.hex_a7.hex_db.Def_BrownianMotion_Continuity_IsKolmogorovProcess_F000_BM8fd8dc52
import Mathlib.Data.Set.FiniteExhaustion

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

namespace Asymptotics
namespace IsEquivalent
protected theorem _root_.Prove2MeSourceProof.h_0a011b0f5577644e90099faf {α : Type*}
    {t u : α → ℝ} (hu : 0 ≤ u) {l : Filter α} (h : t ~[l] u) {r : ℝ} :
    t ^ r ~[l] u ^ r := by
  obtain ⟨φ, hφ, htφu⟩ := IsEquivalent.exists_eq_mul h
  rw [isEquivalent_iff_exists_eq_mul]
  have hφr : Tendsto ((fun x ↦ x ^ r) ∘ φ) l (𝓝 1) := by
    rw [← Real.one_rpow r]
    refine Tendsto.comp ?_ hφ
    exact ContinuousAt.tendsto (Real.continuousAt_rpow_const _ _ (by left; norm_num))
  use (· ^ r) ∘ φ, hφr
  conv => enter [3]; change fun x ↦ φ x ^ r * u x ^ r
  filter_upwards [Filter.Tendsto.eventually_const_lt (zero_lt_one) hφ, htφu] with x hφ_pos htu'
  simp [← Real.mul_rpow (le_of_lt hφ_pos) (hu x), htu']
end IsEquivalent
end Asymptotics

end aux

namespace ProbabilityTheory

variable {T Ω E : Type*} {mΩ : MeasurableSpace Ω}
  {X : T → Ω → E} {c : ℝ≥0∞} {d p q : ℝ} {M β : ℝ≥0} {P : Measure Ω}
  {U : Set T}

section PseudoEMetricSpace

variable [PseudoEMetricSpace T] [PseudoEMetricSpace E] [MeasurableSpace E] [BorelSpace E]

end PseudoEMetricSpace

end ProbabilityTheory


