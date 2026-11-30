-- Prove2me | solution 1 for GlobalTheory.canonGauge_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:07:50.230235+00:00
-- url     : https://prove2.me/submissions/b19f7dd6-4ddb-4d09-a531-b7486ab43e4c

import Mathlib
import Definitions.hex_02.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ChartChg
import Definitions.hex_d4.hex_64.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_WickOperatorVanishing
import Definitions.hex_25.hex_f3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GEWick
import Definitions.hex_92.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_CanonGaugeOfLog
import Definitions.hex_fe.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_PderivSecondEvFirstPointEqZero
import Definitions.hex_dc.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_CanonGaugeExists
import Theorems.hex_e2.hex_a6.Thm_GlobalTheory_FormalLog_logSt_and_logDerivSt
import Theorems.hex_d7.hex_6f.Thm_GlobalTheory_canonGauge_of_log


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : CanonGaugeSt :=
  canonGauge_of_log FormalLog.logSt_and_logDerivSt.1
end GlobalTheory
