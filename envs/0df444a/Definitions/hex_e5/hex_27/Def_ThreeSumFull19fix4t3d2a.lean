-- Prove2me | Definitions.hex_e5.hex_27.Def_ThreeSumFull19fix4t3d2a
-- name    : ThreeSumFull19fix4t3d2a
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T08:13:45.570781+00:00
-- url     : https://prove2.me/theorems/e527d7dc-3d6f-5163-96aa-497fb889f909
-- title:
--   ThreeSumFull19fix4t3d2a
-- statement:
--   ThreeSumFull19fix4t3d2a is the first chunk of the t3d2 repair in the ThreeSum development, importing the published Def_ThreeSumFull19fix4t3d1 module and Mathlib. It proves the exact next-frontier order identity for the actual expansion in the ReportingHostPositive unit, relating positiveChildren to the filtered childPrefixes.

import Definitions.hex_40.hex_1f.Def_ThreeSumFull19fix4t3d1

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

variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]

theorem positiveChildren_eq_filter {h J k : ℕ} (I : Finset (RawItem h J α β γ))
    (w : Wanted h J α) (pre : List (Finset (Fin (512*h)))) (hk : k < J) :
    positiveChildren I w pre hk =
      (childPrefixes w.2.2 pre hk).filter (fun next => 0 < prefixQuery I w (k+1) next) := by
  unfold positiveChildren
  change (LightReportingFilter.selected
    (fun i => prefixQuery I w (k+1) ((childPrefixes w.2.2 pre hk)[i]?.getD [])) (groupSize h)).map
      (fun i => (childPrefixes w.2.2 pre hk)[i]?.getD []) = _
  rw [← childPrefixes_length w.2.2 pre hk]
  exact selected_map (childPrefixes w.2.2 pre hk) [] (prefixQuery I w (k+1))

end ThreeSum.ReportingHostPositive
end


