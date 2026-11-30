-- Prove2me | Definitions.hex_ed.hex_2d.Def_Physlib_SpaceAndTime_Time_Basic
-- name    : Physlib_SpaceAndTime_Time_Basic
-- status  : Definition
-- author  : @scuba8684
-- created : 2026-11-30T03:11:29.318706+00:00
-- url     : https://prove2.me/theorems/ed2d5d7c-39e9-5160-97d8-1b93c828f07d
-- title:
--   Time as an affine space
-- statement:
--   Instants of time form an affine space over the reals. A time difference is a real displacement and adding a displacement translates an instant.
-- source:
--   https://github.com/leanprover-community/physlib/blob/ef0190f1b59a6504b8e4f7815a24fecbcce7f90c/Physlib/SpaceAndTime/Time/Basic.lean#L1-L111

import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-
Copyright (c) 2025 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Tooby-Smith
-/

/-!
# Time

`Time` represents instants with a fixed but arbitrary unit and orientation. It is an
affine space over `ℝ`: two instants determine a real-valued elapsed time, and adding
such a duration to an instant produces another instant. There is no distinguished zero.

The field `Time.val` is an implementation coordinate, not a frame-relative time
coordinate. A reference frame chooses its own time origin. Import
`Physlib.SpaceAndTime.Time.InnerProductSpace` to use the inner product space structure with the
implicit origin `Time.mk 0`, including addition of instants, norms, and derivatives.

-/

@[expose] public noncomputable section

open scoped Manifold ContDiff

/-!
# A. The `Time` type
-/

/-- An instant in time with a given unit and orientation, but no distinguished origin. -/
@[ext]
structure Time where
  /-- The implementation coordinate associated with an instant. -/
  val : ℝ

namespace Time

instance : Nonempty Time := ⟨⟨0⟩⟩

/-!
# B. The affine structure
-/

instance : VAdd ℝ Time where
  vadd dt t := ⟨dt + t.val⟩

@[simp]
lemma vadd_val (dt : ℝ) (t : Time) : (dt +ᵥ t).val = dt + t.val := rfl

instance : VSub ℝ Time where
  vsub t₁ t₂ := t₁.val - t₂.val

@[simp]
lemma vsub_eq_val (t₁ t₂ : Time) : t₁ -ᵥ t₂ = t₁.val - t₂.val := rfl

instance : AddTorsor ℝ Time where
  zero_vadd t := by ext; simp
  add_vadd dt₁ dt₂ t := by ext; simp [add_assoc]
  vsub_vadd' t₁ t₂ := by ext; simp
  vadd_vsub' dt t := by simp

/-!
# C. The metric and manifold structure
-/

instance : MetricSpace Time := metricSpaceOfNormedAddCommGroupOfAddTorsor ℝ Time

instance : NormedAddTorsor ℝ Time where
  dist_eq_norm' _ _ := rfl

instance : ChartedSpace ℝ Time :=
  let chartAt t := (Homeomorph.vaddConst t).symm.toOpenPartialHomeomorph
  { chartAt,
    atlas := Set.range chartAt,
    mem_chart_source := Set.mem_univ,
    chart_mem_atlas := by simp }

instance : IsManifold 𝓘(ℝ, ℝ) ω Time := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨_, rfl⟩ ⟨_, rfl⟩
  exact contDiff_id.add contDiff_const |>.sub contDiff_const |>.contDiffOn

end Time


