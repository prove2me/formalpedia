-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__order_gPsi_e34481e51390
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:44:44.088134+00:00
-- url     : https://prove2.me/submissions/2bb2704a-834f-456e-9945-6c5eaa3c4812

import Definitions.hex_bd.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_IsResidueClassZero
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_20.hex_5e.Def_Formalism_LocalRingCardinality_SpanPowerMembership_GatTies
import Definitions.hex_06.hex_23.Def_Formalism_LocalRingCardinality_SpanPowerMembership_GatAdd
import Theorems.hex_4d.hex_89.Thm_P2M_Formalism_BasicNotions_Examples__orderOf_iotaH_4b9a44854464
import Theorems.hex_c7.hex_27.Thm_P2M_Formalism_BasicNotions_Examples__iotaH_hP_5444f81e0d6d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂
open Formalism.MainNotions.G Formalism.FrobeniusOrbits NumberField LevelValuationRings
variable (D : D7) {p : ℕ}
namespace Formalism.BasicNotions.Examples₂
theorem _root_.solution (S : Served D.host p) : orderOf (gPsi S) = addOrderOf (hP D p) := by
  rw [(ord_spec S).1, ← iotaH_hP D S, orderOf_iotaH]
end Formalism.BasicNotions.Examples₂
