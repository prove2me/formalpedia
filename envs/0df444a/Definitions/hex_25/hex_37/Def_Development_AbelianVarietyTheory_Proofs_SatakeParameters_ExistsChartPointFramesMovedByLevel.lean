-- Prove2me | Definitions.hex_25.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsChartPointFramesMovedByLevel
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsChartPointFramesMovedByLevel
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T06:21:29.532761+00:00
-- url     : https://prove2.me/theorems/25370b41-b9e6-5135-bd92-12bbcb25a3e9
-- title:
--   Exists Chart Point Frames Moved By Level
-- statement:
--   Definitions and structural lemmas for Exists Chart Point Frames Moved By Level, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsChartPointFramesMovedByLevel.lean

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_c1.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmulCompSmul
import Definitions.hex_b5.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChartPointRightTranslateByLevelCoupledStep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV GlobalTheory.TwU GlobalTheory.TwV
namespace GlobalTheory.LevSrcPt
open GlobalTheory.CplPt GlobalTheory.TopStep GlobalTheory.TopLaw
end GlobalTheory.LevSrcPt


