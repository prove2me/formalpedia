-- Prove2me | Definitions.hex_d0.hex_46.Def_BrownianMotion_Continuity_HasBoundedInternalCoveringNumber_F000_BM8fd8dc52
-- name    : BrownianMotion_Continuity_HasBoundedInternalCoveringNumber_F000_BM8fd8dc52
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:47:41.995625+00:00
-- url     : https://prove2.me/theorems/d046c73b-41f9-5ffd-869e-69b7f7c5ae96
-- title:
--   BrownianMotion definitions: Has Bounded Internal Covering Number
-- statement:
--   This module preserves the definitions and supporting declarations in the Has Bounded Internal Covering Number development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/HasBoundedInternalCoveringNumber.lean#L46-L54

import Definitions.hex_7c.hex_47.Def_BrownianMotion_Continuity_CoveringNumber_F000_BM8fd8dc52
import Definitions.hex_d0.hex_27.Def_BrownianMotion_P2MCompat_Mathlib_Topology_MetricSpace_CoveringExponent_F000

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Covers by sets with bounded covering exponent

-/

@[expose] public section

open MeasureTheory Metric
open scoped ENNReal NNReal

variable {T : Type*} [PseudoEMetricSpace T] {A : Set T} {c : ℝ≥0∞} {ε : ℝ≥0} {d : ℝ}

structure IsCoverWithBoundedCoveringNumber (C : ℕ → Set T) (A : Set T) (c : ℕ → ℝ≥0∞) (d : ℕ → ℝ)
    where
  c_ne_top : ∀ n, c n ≠ ∞
  d_pos : ∀ n, 0 < d n
  isOpen : ∀ n, IsOpen (C n)
  totallyBounded : ∀ n, TotallyBounded (C n)
  hasBoundedCoveringNumber : ∀ n, HasCoveringExponent (C n) (c n) (d n)
  mono : ∀ n m, n ≤ m → C n ⊆ C m
  subset_iUnion : A ⊆ ⋃ i, C i


