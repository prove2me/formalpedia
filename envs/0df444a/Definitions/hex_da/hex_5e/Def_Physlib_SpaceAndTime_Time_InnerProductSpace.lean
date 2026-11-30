-- Prove2me | Definitions.hex_da.hex_5e.Def_Physlib_SpaceAndTime_Time_InnerProductSpace
-- name    : Physlib_SpaceAndTime_Time_InnerProductSpace
-- status  : Definition
-- author  : @scuba8684
-- created : 2026-11-30T03:25:36.070192+00:00
-- url     : https://prove2.me/theorems/da5efe71-eb78-5a3e-b72f-34a0840f02d0
-- title:
--   The real inner product model of time
-- statement:
--   The real normed and inner product structures on time used by the derivative constructions in the mechanics model.
-- source:
--   https://github.com/leanprover-community/physlib/blob/ef0190f1b59a6504b8e4f7815a24fecbcce7f90c/Physlib/SpaceAndTime/Time/InnerProductSpace.lean#L1-L429

import Definitions.hex_ed.hex_2d.Def_Physlib_SpaceAndTime_Time_Basic
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-
Copyright (c) 2025 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Tooby-Smith
-/

/-!
# Time as an inner product space

## i. Overview

In this module we equip the affine type `Time` with a real inner product space structure,
choosing the implicit origin represented by `Time.mk 0`. The units and orientation agree with the
real-valued displacements defined in `Physlib.SpaceAndTime.Time.Basic`.

We note that this is the version of time most often used in undergraduate and
non-mathematical physics.

The choice of units or origin can be made on a case-by-case basis, as
long as they are done consistently. However, since the choice of units and origin is
left implicit, Lean will not catch inconsistencies in the choice of units or origin when
working with `Time`.

For example, for the classical mechanics system corresponding to the harmonic oscillator,
one can take the origin of time to be the time at which the initial conditions are specified,
and the units can be taken as anything as long as the units chosen for time `t` and
the angular frequency `ω` are consistent.

With this choice, `Time` becomes a 1d vector space over `ℝ` with an inner product.

## ii. Key results

- `toRealCLE` : The continuous linear equivalence from `Time` to `ℝ`.

## iii. Table of contents

- A. Instances on Time
  - A.1. Natural numbers as elements of `Time`
  - A.2. Real numbers as elements of `Time`
  - A.3. Time is inhabited
  - A.4. The order on `Time`
  - A.5. Addition of times
  - A.6. Negation of times
  - A.7. Subtraction of times
  - A.8. Scalar multiplication of time
  - A.9. Module on `Time`
  - A.10. Norm of time
  - A.11. Inner product on `Time`
  - A.12. Decidability of `Time`
  - A.13. Measurability of `Time`
- B. Basis of `Time`
- C. Maps from `Time` to `ℝ`

## iv. References

* None.
-/

@[expose] public section

namespace Time

/-!

## A. Instances on Time

-/

/-!

### A.1. Natural numbers as elements of `Time`

-/

instance : NatCast Time where
  natCast n := ⟨n⟩

/-- The casting of a natural number to an element of `Time`. This corresponds to a choice of
(1) zero point in time, and (2) a choice of metric on time (defining `1`). -/
instance {n : ℕ} : OfNat Time n where
  ofNat := ⟨n⟩

@[simp]
lemma ofNat_val {n : ℕ} : val (OfNat.ofNat n : Time) = n := rfl

lemma one_ne_zero : (1 : Time) ≠ (0 : Time) :=
  mt (congrArg val) (Nat.cast_injective.ne Nat.one_ne_zero)

@[simp]
lemma zero_val : val 0 = 0 := by exact_mod_cast ofNat_val (n := 0)

@[simp]
lemma one_val : val 1 = 1 := by exact_mod_cast ofNat_val (n := 1)

/-!

### A.2. Real numbers as elements of `Time`

-/

instance : Coe ℝ Time where
  coe r := ⟨r⟩

instance : Coe Time ℝ where
  coe := Time.val

/-!

### A.3. Time is inhabited

-/

instance : Inhabited Time where
  default := 0

/-!

### A.4. The order on `Time`

-/

/-- The choice of an orientation on `Time`. -/
instance : LE Time where
  le t1 t2 := t1.val ≤ t2.val

lemma le_def (t1 t2 : Time) :
    t1 ≤ t2 ↔ t1.val ≤ t2.val := Iff.rfl

instance : PartialOrder Time where
  le_refl t := by simp [le_def]
  le_trans t1 t2 t3 := by simp [le_def]; exact le_trans
  le_antisymm t1 t2 h1 h2 := by simp_all [le_def]; ext; exact le_antisymm h1 h2

/-!

### A.5. Addition of times

-/

instance : Add Time where
  add t1 t2 := ⟨t1.val + t2.val⟩

@[simp]
lemma add_val (t1 t2 : Time) :
    (t1 + t2).val = t1.val + t2.val := rfl

/-!

### A.6. Negation of times

-/

instance : Neg Time where
  neg t := ⟨-t.val⟩

@[simp]
lemma neg_val (t : Time) :
    (-t).val = -t.val := rfl

/-!

### A.7. Subtraction of times

-/

instance : Sub Time where
  sub t1 t2 := ⟨t1.val - t2.val⟩

@[simp]
lemma sub_val (t1 t2 : Time) :
    (t1 - t2).val = t1.val - t2.val := rfl

/-!

### A.8. Scalar multiplication of time

-/

instance : SMul ℝ Time where
  smul k t := ⟨k * t.val⟩

@[simp]
lemma smul_real_val (k : ℝ) (t : Time) :
    (k • t).val = k * t.val := rfl

/-!

### A.9. Module on `Time`

-/

instance : AddGroup Time where
  add_assoc t1 t2 t3 := by ext; simp [add_assoc]
  zero_add t := by ext; simp [zero_add]
  add_zero t := by ext; simp [add_zero]
  neg_add_cancel t := by ext; simp [neg_add_cancel]
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : AddCommGroup Time where
  add_comm := by intros; ext; simp [add_comm]

instance : Module ℝ Time where
  one_smul t := by ext; simp
  smul_add k t1 t2 := by ext; simp [mul_add]
  smul_zero k := by ext; simp [mul_zero]
  add_smul k1 k2 t := by ext; simp [add_mul]
  mul_smul k1 k2 t := by ext; simp [mul_assoc]
  zero_smul t := by ext; simp

/-!

### A.10. Norm of time

-/

instance : Norm Time where
  norm t := ‖t.val‖

lemma norm_eq_val (t : Time) :
    ‖t‖ = ‖t.val‖ := rfl

lemma dist_eq_val (t1 t2 : Time) :
    dist t1 t2 = ‖t1.val - t2.val‖ := rfl

instance : SeminormedAddCommGroup Time where
  dist_eq t1 t2 := by
    simp [dist_eq_val, norm_eq_val]
    rw [abs_eq_iff_mul_self_eq]
    ring

instance : NormedAddCommGroup Time where
  dist_eq t1 t2 := by
    simp [dist_eq_val, norm_eq_val]
    rw [abs_eq_iff_mul_self_eq]
    ring

instance : NormedSpace ℝ Time where
  norm_smul_le k t := by simp [abs_mul, norm]

/-!

### A.11. Inner product on `Time`

-/

open InnerProductSpace

instance : Inner ℝ Time where
  inner t1 t2 := t1.val * t2.val

@[simp]
lemma inner_def (t1 t2 : Time) :
    ⟪t1, t2⟫_ℝ = t1.val * t2.val := rfl

noncomputable instance : InnerProductSpace ℝ Time where
  norm_sq_eq_re_inner := by intros; simp [norm]; ring
  conj_inner_symm := by intros; simp [inner_def]; ring
  add_left := by intros; simp [inner_def, add_mul]
  smul_left := by intros; simp [inner_def]; ring

/-!

### A.12. Decidability of `Time`

-/

noncomputable instance : DecidableEq Time := fun t1 t2 =>
  decidable_of_iff (t1.val = t2.val) (Time.ext_iff.symm)

/-!

### A.13. Measurability of `Time`

-/

instance : MeasurableSpace Time := borel Time

instance : BorelSpace Time where
  measurable_eq := by rfl

/-!

## B. Basis of `Time`

-/

open MeasureTheory

@[simp]
lemma rank_eq_one : Module.rank ℝ Time = 1 :=
  rank_eq_one_iff.mpr ⟨1, one_ne_zero, fun v => ⟨v.val, Time.ext (by simp)⟩⟩

instance : FiniteDimensional ℝ Time := Module.finite_of_rank_eq_one rank_eq_one

/-!

## C. Maps from `Time` to `ℝ`

-/

/-- The continuous linear map from `Time` to `ℝ`. -/
noncomputable def toRealCLM : Time →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  {
  toFun := Time.val
  map_add' := by simp
  map_smul' := by simp }

end Time


