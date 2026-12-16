-- Prove2me | Definitions.hex_68.hex_de.Def_AdaptiveRefresh_Main_Reduction_SchedulerRootReportRestore
-- name    : AdaptiveRefresh_Main_Reduction_SchedulerRootReportRestore
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-16T13:00:58.199484+00:00
-- url     : https://prove2.me/theorems/68de0a86-d45d-5480-b9f1-30ffed174d0a
-- title:
--   Saved first report and root restoration frame
-- statement:
--   Record the saved report, protected child banks, and inputs preserved by the root restoration handler.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_f4.hex_75.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialBackup
import Definitions.hex_f5.hex_f2.Def_AdaptiveRefresh_Main_Reduction_SchedulerLedgerInvariant
import Definitions.hex_af.hex_d8.Def_AdaptiveRefresh_Main_Reduction_SchedulerDrawLaw

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

open private initialReportCell from Definitions.hex_f4.hex_75.Def_AdaptiveRefresh_Main_Reduction_SchedulerInitialBackup

structure SchedulerSavedInitialReport (origin current : ArithmeticState) : Prop where
  sameWidth : current.nr 2 = origin.nr 2
  sameFloor : current.nr 56 = origin.nr 56
  saved : let bits := origin.nr 2
    let floor := origin.nr 56
    let count := origin.nm (initialReportCell bits floor 1 0)
    ∀ i < 3*count+1,
      current.nm (initialReportCell bits floor (2^bits-1) i) = origin.nm (initialReportCell bits floor 1 i)
  outside : let bits := origin.nr 2
    let floor := origin.nr 56
    let count := origin.nm (initialReportCell bits floor 1 0)
    ∀ j, (∀ i < 3*count+1, j ≠ childDataCell i) →
      current.nm (contextAddress bits 1 (floor+j)) = origin.nm (contextAddress bits 1 (floor+j))
  real : contextBankView current.rm (origin.nr 56) (origin.nr 2) 1 =
    contextBankView origin.rm (origin.nr 56) (origin.nr 2) 1

/-- Restoration can change context 1's report. The physical input
arrays, metadata, and every sampler or unallocated bank are framed. -/
structure SchedulerRootRestoreFrame (s t : ArithmeticState) : Prop where
  width : t.nr 2 = s.nr 2
  floor : t.nr 56 = s.nr 56
  metadata : t.nr 57 = s.nr 57
  allocation : t.nr 59 = s.nr 59
  banks : ∀ ctx < 2^s.nr 2, ctx ≠ 1 → ∀ i,
    contextBankView t.nm (s.nr 56) (s.nr 2) ctx i =
      contextBankView s.nm (s.nr 56) (s.nr 2) ctx i ∧
    contextBankView t.rm (s.nr 56) (s.nr 2) ctx i =
      contextBankView s.rm (s.nr 56) (s.nr 2) ctx i
  arrays : ∀ i < s.nr 56, t.nm i = s.nm i ∧ t.rm i = s.rm i
  registers : ∀ j ∈ ([38,41,58,61] : List ℕ), t.nr j = s.nr j
  strength : t.rr 62 = s.rr 62

end AdaptiveRefresh.Main.Reduction


