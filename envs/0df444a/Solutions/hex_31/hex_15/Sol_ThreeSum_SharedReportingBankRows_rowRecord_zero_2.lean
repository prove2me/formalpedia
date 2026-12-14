-- Prove2me | solution 2 for ThreeSum.SharedReportingBankRows.rowRecord_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T04:43:51.296485+00:00
-- url     : https://prove2.me/submissions/9358f4b6-eabf-4a90-8df6-d40d34f7e29f

import Mathlib
import Definitions.hex_4e.hex_5d.Def_Submission_ThreeSum_SharedReportingBankLevels
import Definitions.hex_28.hex_92.Def_Submission_ThreeSum_SharedReportingBankSourceBounds
import Definitions.hex_1c.hex_cf.Def_Submission_ThreeSum_SharedReportingBankRows
set_option autoImplicit false
open ThreeSum ThreeSum.SharedReportingBankRows
open Light GlobalEncoding BlockIndexedQuery BlockSourceOccurrenceOrder
open SharedReportingBankData SharedReportingBankLayout SharedReportingBankLevels
open LightReportingPrefixCatalog LightReportingSuffixCatalog ReportingHostLevelData
set_option maxHeartbeats 120000
theorem solution (record K : ℕ) : rowRecord record K 0=record := by
  try intros
  first | rfl | trivial | simp | (ext; simp) | omega | norm_num | simp_all
