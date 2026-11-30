-- Prove2me | Definitions.hex_b5.hex_c9.Def_StochLean_Analysis_PathVariation_Basic_F003
-- name    : StochLean_Analysis_PathVariation_Basic_F003
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-24T18:01:50.421976+00:00
-- url     : https://prove2.me/theorems/b5c9ac6d-a109-4c66-814a-6f29dc73f32a
-- title:
--   StochLean: Analysis.PathVariation.Basic F003
-- statement:
--   Defines the empty time partition of the zero horizon and the single-cell partition of any nonnegative horizon $T$, with endpoints zero and $T$.
-- source:
--   https://github.com/FredericaBernkastel1/Stochastic-Process-lean-lib/blob/e6741e1836ce4baf40250809611d560f0e62d07e/StochLean/Analysis/PathVariation/Basic.lean#L63-L77

import Definitions.hex_d0.hex_81.Def_StochLean_Analysis_PathVariation_Basic_F000

/-
Copyright (c) 2026 StochLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: StochLean contributors
-/

/-!
# Deterministic variation along finite partitions

This layer has no probability space or filtration. Partitions may repeat endpoints;
zero-length cells contribute zero to quadratic variation. The empty partition is
available precisely at horizon zero. Raw stochastic brackets, which retain the
initial square, are not defined here.
-/

@[expose] public section

open Filter Finset
open scoped NNReal Topology BigOperators

namespace StochLean

namespace TimePartition

variable {T : ℝ≥0}

def empty : TimePartition 0 where
  size := 0
  point := fun _ ↦ 0
  monotone_point := monotone_const
  first_eq_zero := rfl
  last_eq_horizon := rfl
def single (T : ℝ≥0) : TimePartition T where
  size := 1
  point := ![0, T]
  monotone_point := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  first_eq_zero := rfl
  last_eq_horizon := rfl
end TimePartition

variable {T : ℝ≥0}

end StochLean


