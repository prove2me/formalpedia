-- Prove2me | Definitions.hex_e7.hex_86.Def_MTightCornerChenResidualExcess
-- name    : MTightCornerChenResidualExcess
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T19:58:15.812262+00:00
-- url     : https://prove2.me/theorems/e7868bcb-1661-59cf-95c7-d24230e46c87
-- title:
--   Matroid prophet module Submission.TightCorner.ChenResidualExcess
-- statement:
--   Module `Submission.TightCorner.ChenResidualExcess` of the one-sample matroid prophet construction (mvp593/math matroid-prophet, crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/TightCorner/ChenResidualExcess.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1.

import Definitions.hex_67.hex_9f.Def_MTightCornerParameters
import Definitions.hex_04.hex_22.Def_MTightCornerRecordSignPatterns
import Mathlib
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.LinearCombination

/-! Use the largest nonnegative excess among fixed-family residuals whose masks
match the seed. No measurable choice of chronological certificates is needed. -/

namespace TightCorner
open Finset

noncomputable def chenRoleExcess {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ι → Fin 6) (R : Finset ι) : ℝ :=
  (R.card : ℝ) - ((mu : ℝ) - 1 / 4) * (recordSixRoleAssignmentClass r 1).card -
    (mu : ℝ) * (recordSixRoleAssignmentClass r 2).card -
    (mu : ℝ) * (recordSixRoleAssignmentClass r 3).card -
    (mu : ℝ) * (recordSixRoleAssignmentClass r 4).card -
    (nu : ℝ) * (recordSixRoleAssignmentClass r 5).card

private noncomputable def chenResidualExcessValues {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : (ι → Fin 6) → Finset (Finset ι))
    (event : (ι → Fin 6) → Finset ι → Prop) : Finset ℝ := by
  classical
  exact insert 0 (((univ : Finset ((ι → Fin 6) × Finset ι)).filter fun q =>
      q.2 ∈ F q.1 ∧ event q.1 q.2).image fun q => chenRoleExcess q.1 q.2)

noncomputable def chenResidualExcess {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : (ι → Fin 6) → Finset (Finset ι))
    (event : (ι → Fin 6) → Finset ι → Prop) : ℝ := by
  classical
  exact (chenResidualExcessValues F event).sup' (⟨0, mem_insert_self 0 _⟩) id

theorem chenResidualExcess_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : (ι → Fin 6) → Finset (Finset ι)) (event : (ι → Fin 6) → Finset ι → Prop) :
    0 ≤ chenResidualExcess F event := by
  classical
  exact le_sup' id (by simp [chenResidualExcessValues] : 0 ∈ chenResidualExcessValues F event)

theorem chenRoleExcess_le_residualExcess {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → Fin 6) → Finset (Finset ι)} {event : (ι → Fin 6) → Finset ι → Prop}
    {r : ι → Fin 6} {R : Finset ι} (hR : R ∈ F r) (he : event r R) :
    chenRoleExcess r R ≤ chenResidualExcess F event := by
  classical
  apply le_sup' id
  apply mem_insert_of_mem
  exact mem_image.mpr ⟨(r, R), mem_filter.mpr ⟨mem_univ _, hR, he⟩, rfl⟩

theorem lt_chenResidualExcess_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : (ι → Fin 6) → Finset (Finset ι)) (event : (ι → Fin 6) → Finset ι → Prop)
    {x : ℝ} (hx : 0 ≤ x) : x < chenResidualExcess F event ↔
      ∃ r R, R ∈ F r ∧ event r R ∧ x < chenRoleExcess r R := by
  classical
  have hne : (chenResidualExcessValues F event).Nonempty := ⟨0, mem_insert_self 0 _⟩
  refine (Finset.lt_sup'_iff (f := id) (a := x) hne).trans ?_
  constructor
  · rintro ⟨y, hy, hlt⟩
    rcases mem_insert.mp hy with rfl | hy
    · exact (not_lt_of_ge hx hlt).elim
    · obtain ⟨⟨r, R⟩, hq, rfl⟩ := mem_image.mp hy
      exact ⟨r, R, (mem_filter.mp hq).2.1, (mem_filter.mp hq).2.2, hlt⟩
  · rintro ⟨r, R, hR, he, hlt⟩
    exact ⟨chenRoleExcess r R, mem_insert_of_mem (mem_image.mpr
      ⟨(r, R), mem_filter.mpr ⟨mem_univ _, hR, he⟩, rfl⟩), hlt⟩

/-- Chen (21), before averaging or bounding the generator draw. -/
theorem chen_residual_resource {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ι → Fin 6) (R : Finset ι) (sigma err : ℝ)
    (hsafe : sigma ≤ (kappa : ℝ) * (recordSixRoleAssignmentClass r 5).card + R.card)
    (herr : chenRoleExcess r R ≤ err) :
    sigma + (recordSixRoleAssignmentClass r 1).card / 4 ≤
      (K : ℝ) * (recordSixRoleAssignmentClass r 5).card +
      (mu : ℝ) * ((↑(recordSixRoleAssignmentClass r 1).card : ℝ) +
        (recordSixRoleAssignmentClass r 2).card + (recordSixRoleAssignmentClass r 3).card +
        (recordSixRoleAssignmentClass r 4).card) + err := by
  unfold chenRoleExcess at herr
  push_cast [K]
  linear_combination hsafe + herr

end TightCorner


