-- Prove2me | solution 3 for ThreeSum.LightReportingPositiveMasks.ofFn_getD_map
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:59:17.146283+00:00
-- url     : https://prove2.me/submissions/2aa0ee18-d344-4ae4-9990-4ab1652dd5c2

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold xs.length; try unfold i.val; try unfold getD; first | rfl | omega | ring | norm_num | simp_all | grind)
