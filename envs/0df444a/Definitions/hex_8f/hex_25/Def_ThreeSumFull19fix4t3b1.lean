-- Prove2me | Definitions.hex_8f.hex_25.Def_ThreeSumFull19fix4t3b1
-- name    : ThreeSumFull19fix4t3b1
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T07:37:11.452554+00:00
-- url     : https://prove2.me/theorems/8f25c050-c42c-58da-870d-454d732d2fea
-- title:
--   ThreeSumFull19fix4t3b1
-- statement:
--   ThreeSumFull19fix4t3b1 is a chunk in the ThreeSum development, the first piece of the t3b-repair finer split of the burned 19fix4t3b chunk, following the published Def_ThreeSumFull19fix4t3a chunk. It gives the unit preamble and the body/program/time definitions for the light reporting catalog expansion.

import Definitions.hex_ca.hex_b4.Def_ThreeSumFull19fix4t3a

import Mathlib

set_option autoImplicit false

section
/-! unit: Submission.ThreeSum.LightReportingCatalogExpand (stage 1 of 3: program definitions) -/


/-!
# Complete parent expansion through an actual shared shrinking-suffix catalog

This program constructs every ordered child mask pair, locates its own cached
box through the physical sorted index, runs the exact original raw-count
query, and stably compacts positive child positions. It requires no supplied
per-child box addresses and retains the complete source/catalog storage.
-/

namespace ThreeSum.LightReportingCatalogExpand

open Light Finset ThreeSum.SubsetAddress ThreeSum.LightPascal
open BlockRows BlockIndex BlockMaskLayout BlockForced BlockEncoding BlockIndexedQuery StoredReporting
open GlobalEncoding LocalCoverBounds RawIncidences RawReporting RawPrefixCounts LightBlockQuery
open ReportingHostSuffix ReportingHostPrefixOrder LightReportingPrefixCatalog LightReportingSuffixCatalog
open ReportingHostMasks LightBlockChildrenIndexed

set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

variable {lim : Limits}
variable {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
  [DecidableEq α] [DecidableEq β] [DecidableEq γ]

def body (pChildren pLevel : ℕ) : Stmt :=
  (Stmt.seq (
  .call pChildren [v 0,v 1,v 2,v 3,v 4,v 5,v 6,v 7,v 8,v 9] 26 ) (
  .call pLevel [v 0,v 10,v 11,v 12,v 12,v 11,v 25,v 13,v 26,v 14,v 15,v 16,v 17,
    v 18,v 19,v 20,v 7,v 8,v 21,v 22,v 24,v 9,v 23] 0
))

def program : Program :=
  ReportingHostRelocation.program LightBlockChildren.program LightReportingCatalogLevel.program ++
    [body 0 45]

def time (h J k t : ℕ) : ℕ :=
  LightBlockChildren.time (width h J) (2*h) h+
    LightReportingCatalogLevel.time h J (k+1) t (groupSize h)+150

end ThreeSum.LightReportingCatalogExpand
end


