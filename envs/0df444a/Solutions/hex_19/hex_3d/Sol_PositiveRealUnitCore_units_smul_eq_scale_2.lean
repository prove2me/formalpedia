-- Prove2me | solution 2 for PositiveRealUnitCore.units_smul_eq_scale
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:32:13.823636+00:00
-- url     : https://prove2.me/submissions/8f0bb2d7-e2e1-4605-95e8-968ddcca5586

import Definitions.hex_dc.hex_4b.Def_Physlib_Units_PositiveRealUnit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-
Copyright (c) 2025 Joseph Tooby-Smith. All rights reserved.
Copyright (c) 2026 Hirotaka Monya. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Tooby-Smith, Hirotaka Monya
-/

/-!
# A. Shared arithmetic for positive-real unit types

`PositiveRealUnitCore` records a unit magnitude and its inverse construction.
Each concrete unit declares this instance explicitly and keeps its own structure.
The inhabited and same-type division instances, rescaling operation, and arithmetic
laws are provided generically. No command or type-specific lemma wrappers are needed.

The arithmetic is adapted from the existing unit modules by Joseph Tooby-Smith.
This interface describes an individual unit type, independently of the selection
and combination of units by `UnitMagnitudeCatalog` and `UnitSystem`.
-/

open NNReal

/-!
## A.1. Representation and instances
-/

open PositiveRealUnitCore

variable {U : Type} [PositiveRealUnitCore U]

/-!
## A.2. Unit ratios
-/

/-!
## A.3. Positive rescaling
-/
theorem solution (u : ℝ≥0ˣ) (x : U) :
    u • x = scale ((u : ℝ≥0) : ℝ) x (by
      have hu : ((u : ℝ≥0) : ℝ) ≠ 0 := by simp [Units.ne_zero u]
      exact lt_of_le_of_ne (by positivity) (Ne.symm hu)) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
