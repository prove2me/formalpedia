-- Prove2me | Definitions.hex_42.hex_27.Def_ThreeSumFull19fix4t3d2cr
-- name    : ThreeSumFull19fix4t3d2cr
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T08:30:02.83548+00:00
-- url     : https://prove2.me/theorems/4227bdf6-0bd4-594e-932d-a672207a846d
-- title:
--   ThreeSumFull19fix4t3d2cr
-- statement:
--   ThreeSumFull19fix4t3d2cr is a chunk in the three-sum development, the 19fix4t3d2c repair successor importing only the published Def_ThreeSumFull19fix4t3d1 module. It proves the frontier_valid estimate: a valid prefix is compatible with the reporting frontier, controlling the exact next-frontier order and raw-mass charges for the actual expansion.

import Definitions.hex_40.hex_1f.Def_ThreeSumFull19fix4t3d1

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

theorem frontier_valid {h J k : ℕ} (I : Finset (RawItem h J α β γ))
    (w : Wanted h J α) (hk : k ≤ J) {pre : List (Finset (Fin (512*h)))}
    (hp : pre ∈ ReportingHostFrontier.frontier I w k) : ValidPrefix w.2.2 k pre :=
  positivePrefix_valid I w pre hk (frontier_positive _ _ hp)

end ThreeSum.ReportingHostPositive
end


