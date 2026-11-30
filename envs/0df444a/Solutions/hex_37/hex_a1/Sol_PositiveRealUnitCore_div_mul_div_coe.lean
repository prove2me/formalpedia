-- Prove2me | solution 1 for PositiveRealUnitCore.div_mul_div_coe
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-30T04:57:20.404595+00:00
-- url     : https://prove2.me/submissions/416cb157-fce6-4155-8e2c-7bb1b1533e3a

import Definitions.hex_dc.hex_4b.Def_Physlib_Units_PositiveRealUnit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Theorems.hex_7e.hex_0e.Thm_PositiveRealUnitCore_val_ne_zero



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

theorem solution (x y z : U) :
    (x / y : ℝ) * (y / z : ℝ) = x / z := by
  change val x / val y * (val y / val z) = val x / val z
  field_simp [val_ne_zero]
