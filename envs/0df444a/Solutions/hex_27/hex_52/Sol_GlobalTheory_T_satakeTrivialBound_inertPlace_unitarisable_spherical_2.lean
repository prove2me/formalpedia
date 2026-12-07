-- Prove2me | solution 2 for GlobalTheory.T.satakeTrivialBound_inertPlace_unitarisable_spherical
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:41:33.020032+00:00
-- url     : https://prove2.me/submissions/b603e470-0764-4996-9828-8ec4921b3a73

import Mathlib
import Definitions.hex_50.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SatakeTrivialBoundInertPlaceUnitarisableSpherica
import Definitions.hex_d3.hex_cd.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TrivialParameterBound
import Definitions.hex_c9.hex_74.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SatakeTrivialBoundInertPlaceUnitarisableSphericaStatement
import Theorems.hex_e8.hex_e9.Thm_GlobalTheory_SatBoundInert_satakeBoundInert


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.IndefiniteRowSideFullHecke.TrivialParameterBound.SatakeBoundInert := by
  first | exact @GlobalTheory.SatBoundInert.satakeBoundInert | exact GlobalTheory.SatBoundInert.satakeBoundInert | (intros; apply GlobalTheory.SatBoundInert.satakeBoundInert <;> assumption)
end _root_.GlobalTheory.T
