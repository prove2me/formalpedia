-- Prove2me | Definitions.hex_62.hex_78.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTConnFinal
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTConnFinal
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T19:10:13.777369+00:00
-- url     : https://prove2.me/theorems/627814da-c732-5459-81cf-831295c48d11
-- title:
--   Cut GCore GTConn Final
-- statement:
--   Definitions and structural lemmas for Cut GCore GTConn Final, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGCoreGTConnFinal.lean

import Definitions.hex_02.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTConnGaugeC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
def GTConnOfLeaves : Prop := GTCLocal → GTCReal → GTCCurv → GTCHol → GTCAnnulus → GTConn
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC


