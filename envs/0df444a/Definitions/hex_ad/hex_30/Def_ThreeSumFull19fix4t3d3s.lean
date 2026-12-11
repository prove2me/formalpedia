-- Prove2me | Definitions.hex_ad.hex_30.Def_ThreeSumFull19fix4t3d3s
-- name    : ThreeSumFull19fix4t3d3s
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T08:33:43.057128+00:00
-- url     : https://prove2.me/theorems/ad3080a8-f630-5133-8b44-4abdca3d0d4a
-- title:
--   ThreeSumFull19fix4t3d3s
-- statement:
--   ThreeSumFull19fix4t3d3s is a chunk in the three-sum development, the 19fix4t3d3 successor importing the published Def_ThreeSumFull19fix4t3d2cr and Def_ThreeSumFull19fix4t3d2a modules. It proves the frontier_step identity gathering stably selected child positions into the exact next reporting frontier, with the parentWork length bound for the actual expansion.

import Definitions.hex_42.hex_27.Def_ThreeSumFull19fix4t3d2cr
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

theorem frontier_step {h J k : ℕ} (I : Finset (RawItem h J α β γ))
    (w : Wanted h J α) (hk : k < J) :
    ReportingHostFrontier.frontier I w (k+1) =
      (ReportingHostFrontier.frontier I w k).flatMap (fun pre => positiveChildren I w pre hk) := by
  simp only [ReportingHostFrontier.frontier,Reporting.frontier,List.filter_flatMap,
    positiveChildren_eq_filter,ReportingHostFrontier.children,dif_pos hk,childPrefixes]

def parentWork {h J : ℕ} (I : Finset (RawItem h J α β γ)) (k t : ℕ) : ℕ :=
  ∑ w : Wanted h J α, (ReportingHostFrontier.frontier I w k).length*
    LightReportingCatalogExpand.time h J k t

theorem parentWork_le {h J k t : ℕ} (I : Finset (RawItem h J α β γ)) (hk : k < J)
    (ht : t ≤ LightBlockQuery.residualSize h J (k+1)+1) :
    parentWork I k t ≤ I.card*
      (25000*(LightBlockQuery.width h J+1)^3*
        (LightSparseQuery.queryItems (LightBlockQuery.residualSize h J (k+1)) t+1)*(groupSize h+1)) := by
  rw [parentWork,← Finset.sum_mul]
  exact Nat.mul_le_mul (total_frontier_length_le_raw_card I (Nat.le_of_lt hk))
    (LightReportingCatalogExpand.time_bound hk ht)

end ThreeSum.ReportingHostPositive
end


