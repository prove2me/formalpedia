-- Prove2me | Definitions.hex_2e.hex_d7.Def_StochLean_Analysis_PathVariation_VectorEnergy_F000
-- name    : StochLean_Analysis_PathVariation_VectorEnergy_F000
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-24T18:57:06.344486+00:00
-- url     : https://prove2.me/theorems/2ed78a6e-a0a2-45f0-81eb-4da2b11fb692
-- title:
--   StochLean: Analysis.PathVariation.VectorEnergy F000
-- statement:
--   Defines the norm-square variation sum of a normed-group-valued path along a finite partition as the sum of squared norms of its increments.
-- source:
--   https://github.com/FredericaBernkastel1/Stochastic-Process-lean-lib/blob/e6741e1836ce4baf40250809611d560f0e62d07e/StochLean/Analysis/PathVariation/VectorEnergy.lean#L40-L42

import Definitions.hex_0a.hex_ab.Def_StochLean_Analysis_PathVariation_Basic_F002
import Definitions.hex_b5.hex_c9.Def_StochLean_Analysis_PathVariation_Basic_F003
import Definitions.hex_23.hex_5a.Def_StochLean_Analysis_PathVariation_Basic_F005
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real

/-
Copyright (c) 2026 StochLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: StochLean contributors
-/

/-! # Vector increment energies bounded by the existing coordinate square sums

These are deterministic finite sums, not a new stochastic bracket. The finite
product uses Mathlib's sup norm; domination by coordinate squares also covers
the empty coordinate type.
-/

@[expose] public section

open Finset Filter
open scoped NNReal

namespace StochLean

noncomputable def normSquareVariationSum {E : Type*} [NormedAddCommGroup E]
    {T : ℝ≥0} (π : TimePartition T) (x : ℝ≥0 → E) : ℝ :=
  ∑ i : Fin π.size, ‖x (π.right i) - x (π.left i)‖ ^ 2
end StochLean


