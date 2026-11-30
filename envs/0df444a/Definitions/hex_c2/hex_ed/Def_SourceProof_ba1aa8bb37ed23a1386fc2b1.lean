-- Prove2me | Definitions.hex_c2.hex_ed.Def_SourceProof_ba1aa8bb37ed23a1386fc2b1
-- name    : SourceProof_ba1aa8bb37ed23a1386fc2b1
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T02:17:35.333768+00:00
-- url     : https://prove2.me/theorems/c2ed4e7c-cd4a-4f44-b09b-7d0599b1442c
-- title:
--   Source proof: pos Semidef brownian Cov Matrix
-- statement:
--   This module preserves the source proof of pos Semidef brownian Cov Matrix in the Projective Limit development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/ProjectiveLimit.lean#L54-L62

import Definitions.hex_10.hex_d9.Def_BrownianMotion_Gaussian_ProjectiveLimit_F000_BM8fd8dc52
import Definitions.hex_9c.hex_18.Def_SourceProof_2c00f679e2a1f5e8a22e6560

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Pre-Brownian motion as a projective limit

-/

@[expose] public section

open MeasureTheory NormedSpace Set
open scoped ENNReal NNReal

namespace L2

variable {ι : Type*} [Finite ι]
variable {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}

/- In an `L2` space, the matrix of intersections of pairs of sets is positive semi-definite. -/

end L2

namespace ProbabilityTheory

variable {ι : Type*} {d : ℕ}

theorem _root_.Prove2MeSourceProof.h_ba1aa8bb37ed23a1386fc2b1 (I : Finset ℝ≥0) :
    (brownianCovMatrix I).PosSemidef := by
  have h : ProbabilityTheory.brownianCovMatrix I =
      fun s t ↦ volume.real ((Icc 0 s.1.toReal) ∩ (Icc 0 t.1.toReal)) := by
    simp [Icc_inter_Icc, max_self, Real.volume_real_Icc, sub_zero, le_inf_iff,
      NNReal.zero_le_coe, and_self, sup_of_le_left]
    rfl
  exact h ▸ _root_.Prove2MeSourceProof.h_2c00f679e2a1f5e8a22e6560 (fun j ↦ measurableSet_Icc)
    (fun j ↦ isCompact_Icc.measure_ne_top)
variable [DecidableEq ι]

end ProbabilityTheory


