-- Prove2me | Definitions.hex_ad.hex_ac.Def_SourceProof_c04e339bb29872202a334605
-- name    : SourceProof_c04e339bb29872202a334605
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:59:30.123514+00:00
-- url     : https://prove2.me/theorems/adac24dc-df43-531b-93d1-2371c5e4385e
-- title:
--   Source proof: subset
-- statement:
--   This module preserves the source proof of subset in the Kolmogorov Chentsov Inequality development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/KolmogorovChentsovInequality.lean#L38-L41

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

namespace Set
namespace FiniteExhaustion
theorem _root_.Prove2MeSourceProof.h_c04e339bb29872202a334605 {α : Type*} {s : Set α} (K : FiniteExhaustion s) (n : ℕ) :
    K n ⊆ s := by
  simp_rw [← K.iUnion_eq]
  exact Set.subset_iUnion K n
end FiniteExhaustion
end Set

end aux

namespace ProbabilityTheory

variable {T Ω E : Type*} {mΩ : MeasurableSpace Ω}
  {X : T → Ω → E} {c : ℝ≥0∞} {d p q : ℝ} {M β : ℝ≥0} {P : Measure Ω}
  {U : Set T}

section PseudoEMetricSpace

variable [PseudoEMetricSpace T] [PseudoEMetricSpace E] [MeasurableSpace E] [BorelSpace E]

end PseudoEMetricSpace

end ProbabilityTheory


