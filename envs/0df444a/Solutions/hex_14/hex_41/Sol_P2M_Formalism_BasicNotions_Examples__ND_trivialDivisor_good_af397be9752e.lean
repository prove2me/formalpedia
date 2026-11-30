-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__ND_trivialDivisor_good_af397be9752e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:21:51.796231+00:00
-- url     : https://prove2.me/submissions/aad55c97-d197-44a4-82b3-7afff958ff8c

import Definitions.hex_d3.hex_20.Def_Formalism_LocalRingCardinality_SpanPowerMembership_TrivialColumnsRamifiedTop
import Definitions.hex_9e.hex_0e.Def_Formalism_LocalRingCardinality_SpanPowerMembership_GPlacesExampleNatAct
import Definitions.hex_82.hex_5a.Def_Formalism_LocalRingCardinality_SpanPowerMembership_TrivialLocalDataRank
import Theorems.hex_7c.hex_35.Thm_P2M_Formalism_BasicNotions_Examples__zeroHLat_good_687ed665e99a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.ND
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Examples₂
variable (K : Type) [Field K] [NumberField K] [StarRing K]
namespace Formalism.BasicNotions.Examples₂.ND
theorem _root_.solution : (div1 K).RR.Good ∧ ∀ u, ((div1 K).Nu u).Good :=
  ⟨zeroHLat_good K, fun _ => oneHLat_good K⟩
end Formalism.BasicNotions.Examples₂.ND
