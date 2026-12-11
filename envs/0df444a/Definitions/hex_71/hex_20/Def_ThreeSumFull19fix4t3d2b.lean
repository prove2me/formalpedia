-- Prove2me | Definitions.hex_71.hex_20.Def_ThreeSumFull19fix4t3d2b
-- name    : ThreeSumFull19fix4t3d2b
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T08:16:27.162704+00:00
-- url     : https://prove2.me/theorems/7120704a-23fb-5156-952a-3f704aa26919
-- title:
--   ThreeSumFull19fix4t3d2b
-- statement:
--   ThreeSumFull19fix4t3d2b is the second chunk of the t3d2 repair in the ThreeSum development, importing the published Def_ThreeSumFull19fix4t3d2a module and Mathlib. It proves an exact length bound for positiveChildren in terms of the group size parameter, within the ReportingHostPositive unit for the actual expansion.

import Definitions.hex_e5.hex_27.Def_ThreeSumFull19fix4t3d2a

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

theorem positiveChildren_length_le {h J k : ℕ} (I : Finset (RawItem h J α β γ))
    (w : Wanted h J α) (pre : List (Finset (Fin (512*h)))) (hk : k < J) :
    (positiveChildren I w pre hk).length ≤ groupSize h := by
  simpa only [positiveChildren,List.length_map] using
    LightReportingFilter.selected_length_le (fun i => prefixQuery I w (k+1) (childAt w.2.2 pre hk i)) (groupSize h)

end ThreeSum.ReportingHostPositive
end


