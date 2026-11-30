-- Prove2me | Definitions.hex_dc.hex_4b.Def_Physlib_Units_PositiveRealUnit
-- name    : Physlib_Units_PositiveRealUnit
-- status  : Definition
-- author  : @scuba8684
-- created : 2026-11-30T03:25:17.862372+00:00
-- url     : https://prove2.me/theorems/dc4bc8e5-be03-5df0-9716-6b41ec88d866
-- title:
--   Positive unit magnitudes
-- statement:
--   The algebra of positive real unit magnitudes, with shared operations on products, ratios, inverse units, scaling, and powers.
-- source:
--   https://github.com/leanprover-community/physlib/blob/ef0190f1b59a6504b8e4f7815a24fecbcce7f90c/Physlib/Units/PositiveRealUnit.lean#L1-L215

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

@[expose] public section

open NNReal

/-!
## A.1. Representation and instances
-/

/-- Common representation API for unit types whose magnitude is a positive real. -/
class PositiveRealUnitCore (U : Type) where
  /-- The underlying real magnitude of a unit. -/
  val : U → ℝ
  /-- Every unit has a strictly positive magnitude. -/
  pos : ∀ x, 0 < val x
  /-- Construct a unit from a positive real magnitude. -/
  ofVal : (r : ℝ) → 0 < r → U
  /-- Construction preserves the supplied magnitude. -/
  val_ofVal : ∀ r hr, val (ofVal r hr) = r
  /-- Reconstructing a unit from its magnitude returns that unit. -/
  ofVal_val : ∀ x, ofVal (val x) (pos x) = x

namespace PositiveRealUnitCore

variable {U : Type} [PositiveRealUnitCore U]

/-- The unit of magnitude one supplies a default unit. -/
instance (priority := 100) instInhabited : Inhabited U where
  default := ofVal 1 (by norm_num)

/-- The ratio of the magnitudes of two units of the same type. -/
noncomputable def ratio (x y : U) : NNReal :=
  ⟨val x / val y, _root_.div_nonneg (pos x).le (pos y).le⟩

/-- Division of two units of the same type is their nonnegative real ratio. -/
noncomputable instance (priority := 100) instHDiv : HDiv U U NNReal where
  hDiv := ratio

/-!
## A.2. Unit ratios
-/

/-!
## A.3. Positive rescaling
-/

/-- Rescale a unit by a strictly positive real factor. -/
def scale (r : ℝ) (x : U) (hr : 0 < r := by norm_num) : U :=
  ofVal (r * val x) (mul_pos hr (pos x))

@[simp]
lemma scale_val_definition_proof (r : ℝ) (x : U) (hr : 0 < r) :
    val (scale r x hr) = r * val x :=
  val_ofVal _ _

/-- Units with equal magnitudes are equal. -/
lemma ext_definition_proof {x y : U} (h : val x = val y) : x = y := by
  rw [← ofVal_val x, ← ofVal_val y]
  congr

/-- The rescaling of a unit magnitude by a strictly positive real, given as a unit of `ℝ≥0`.
  This is `scale` at a factor known to be positive, so the `scale` lemmas may be applied to
  `u • x` after rewriting with `units_smul_eq_scale`. -/
def unitsSMul (u : ℝ≥0ˣ) (x : U) : U :=
  scale ((u : ℝ≥0) : ℝ) x (by
    have hu : ((u : ℝ≥0) : ℝ) ≠ 0 := by simp [Units.ne_zero u]
    exact lt_of_le_of_ne (by positivity) (Ne.symm hu))

/-- A unit magnitude may be rescaled by a strictly positive real, that is by a unit of `ℝ≥0`.
  No action of `ℝ≥0` on `U` can be compatible with the magnitude: taking `a > 0` and `b = 0` in
  `mul_smul` would force `0 • x` to be a fixed point of every rescaling, and no element of `U`
  is. -/
instance instMulActionUnitsNNReal : MulAction ℝ≥0ˣ U where
  smul := unitsSMul
  one_smul x := by
    apply ext_definition_proof
    show val (unitsSMul 1 x) = val x
    simp [unitsSMul]
  mul_smul a b x := by
    apply ext_definition_proof
    show val (unitsSMul (a * b) x) = val (unitsSMul a (unitsSMul b x))
    simp only [unitsSMul, scale_val_definition_proof, Units.val_mul, NNReal.coe_mul]
    ring

end PositiveRealUnitCore


