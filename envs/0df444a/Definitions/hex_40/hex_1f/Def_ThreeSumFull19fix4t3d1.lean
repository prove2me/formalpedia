-- Prove2me | Definitions.hex_40.hex_1f.Def_ThreeSumFull19fix4t3d1
-- name    : ThreeSumFull19fix4t3d1
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T08:02:02.281907+00:00
-- url     : https://prove2.me/theorems/401f52cb-28ab-5a8e-bd86-8f26bfb2c751
-- title:
--   ThreeSumFull19fix4t3d1
-- statement:
--   ThreeSumFull19fix4t3d1 is the first chunk of the t3dv repair in the ThreeSum development, importing the published Def_ThreeSumFull19fix4t3cu module and Mathlib. It develops the initial ReportingHostPositive declarations: the range map lemma, the selected-map identity, frontier positivity, and the positiveChildren definition.

import Definitions.hex_7e.hex_39.Def_ThreeSumFull19fix4t3cu

import Mathlib

set_option autoImplicit false

section
/-! unit: Submission.ThreeSum.ReportingHostPositive (from Submission/Submission/ThreeSum/ReportingHostPositive.lean) -/

/-!
# Exact next-frontier order and raw-mass charges for the actual expansion

Gathering the stably selected child positions produces exactly the recursive
reporting frontier, including its original order and retained multiplicity.
-/

namespace ThreeSum.ReportingHostPositive

open Light Finset ThreeSum.SubsetAddress
open BlockForced StoredReporting GlobalEncoding LocalCoverBounds RawIncidences RawReporting
open LightBlockChildrenIndexed ReportingHostFrontier
open scoped BigOperators

set_option linter.unusedSectionVars false

theorem map_range_getD {α : Type*} (xs : List α) (fallback : α) :
    (List.range xs.length).map (fun i => xs[i]?.getD fallback) = xs := by
  apply List.ext_getElem (by simp)
  intro i hi hi'
  simp only [List.getElem_map,List.getElem_range,List.getElem?_eq_getElem hi',Option.getD_some]

theorem selected_map {α : Type*} (xs : List α) (fallback : α) (q : α → ℕ) :
    (LightReportingFilter.selected (fun i => q (xs[i]?.getD fallback)) xs.length).map
        (fun i => xs[i]?.getD fallback) = xs.filter (fun x => 0 < q x) := by
  change ((List.range xs.length).filter
    ((fun x : α => decide (0 < q x)) ∘ (fun i => xs[i]?.getD fallback))).map
      (fun i => xs[i]?.getD fallback) = _
  rw [← List.filter_map,map_range_getD]

theorem frontier_positive {α : Type*} (children : ℕ → List α) (query : ℕ → List α → ℕ)
    {k : ℕ} {pre : List α} (hp : pre ∈ Reporting.frontier children query k) :
    0 < query k pre := by
  cases k with
  | zero =>
      simp only [Reporting.frontier] at hp
      split at hp
      · have he : pre = [] := List.mem_singleton.mp hp
        simpa only [he] using ‹0 < query 0 []›
      · cases hp
  | succ k =>
      exact of_decide_eq_true (List.mem_filter.mp hp).2

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]

def positiveChildren {h J k : ℕ} (I : Finset (RawItem h J α β γ))
    (w : Wanted h J α) (pre : List (Finset (Fin (512*h)))) (hk : k < J) :
    List (List (Finset (Fin (512*h)))) :=
  (LightReportingFilter.selected (fun i => prefixQuery I w (k+1) (childAt w.2.2 pre hk i))
    (groupSize h)).map (childAt w.2.2 pre hk)


end ThreeSum.ReportingHostPositive
end


