-- Prove2me | solution 2 for ThreeSum.LightReportingPositiveMasks.ofFn_getD_map
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:17:39.612806+00:00
-- url     : https://prove2.me/submissions/307539dd-ca8f-4eb6-af1b-7db8b3194766

import Definitions.hex_32.hex_d7.Def_Submission_ThreeSum_LightReportingGatherPair
import Definitions.hex_06.hex_c0.Def_Submission_ThreeSum_ReportingHostPositive
import Definitions.hex_e1.hex_80.Def_Submission_ThreeSum_LightReportingPositiveMasks
set_option autoImplicit false
open ThreeSum ThreeSum.LightReportingPositiveMasks
open Light Finset ThreeSum.SubsetAddress
open BlockRows BlockIndexedQuery BlockForced StoredReporting GlobalEncoding LocalCoverBounds RawIncidences RawReporting
open LightBlockChildrenIndexed ReportingHostPositive
set_option maxHeartbeats 600000
set_option linter.unusedSectionVars false
theorem solution {α β : Type*} (xs : List α) (fallback : α) (f : α → β) :
    List.ofFn (fun i : Fin xs.length => f (xs[i.val]?.getD fallback)) = xs.map f := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
